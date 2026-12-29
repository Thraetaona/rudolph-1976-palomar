module

public import Frontier.RudolphRimFill.Statements
public import Frontier.RudolphMayer.Proofs
public import Frontier.RudolphProduct.Proofs
public import Frontier.RudolphMeridian.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphRimFill
open Frontier.RudolphSmooth Frontier.RudolphTube Frontier.RudolphSingular
  Frontier.RudolphCircle Frontier.RudolphMeridian Frontier.RudolphSmoothBoundary
  Frontier.RudolphProduct FreeAddCommGroup Set
open scoped unitInterval
noncomputable section

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

private def off (Q : V → ℝ) (a : V) := {x | Q x = 1 ∧ x ≠ a}

private lemma contract (Q : V → ℝ) (hc : Continuous Q)
    (h : ∀ x, x ≠ 0 → 0 < Q x) (sc : ∀ t : ℝ, ∀ x, Q (t • x) = t^2 * Q x)
    (a : V) (ha : Q a = 1) :
    ∃ b : ↥(off Q a), b.val = -a ∧
      (ContinuousMap.const _ b).Homotopic (ContinuousMap.id _) := by
  let X := ↥(off Q a)
  let g := fun (t : I) (x : X) => (t : ℝ) • x.val - (1-(t : ℝ)) • a
  have avoid (t : I) (x : X) (c : ℝ) (cc : 0 ≤ c) : g t x ≠ c • a := by
    intro eq
    have e : (t:ℝ) • x.val = (c+(1-(t:ℝ))) • a := by
      rw [add_smul]
      exact sub_eq_iff_eq_add.mp eq
    have e' := congrArg Q e
    rw [sc,sc,ha,x.property.1] at e'
    have k : (t : ℝ) = c + (1 - (t : ℝ)) := by
      nlinarith [t.property.1,t.property.2]
    rw [← k] at e
    exact x.property.2 (smul_right_injective V (show (t:ℝ) ≠ 0 by linarith) e)
  have nz (t : I) (x : X) : 0 < Q (g t x) := h _ (by simpa using avoid t x 0 le_rfl)
  let f (t : I) (x : X) : X :=
    ⟨(Real.sqrt (Q (g t x)))⁻¹ • g t x,by
      refine ⟨?_,?_⟩
      · rw [sc,inv_pow,Real.sq_sqrt (nz _ _).le,inv_mul_cancel₀ (nz _ _).ne']
      · intro he
        exact avoid t x _ (Real.sqrt_nonneg _) ((inv_smul_eq_iff₀
          (Real.sqrt_pos_of_pos (nz t x)).ne').mp he)⟩
  have an : a ≠ 0 := by
    intro e
    have z := sc 0 a
    rw [zero_smul,← e,ha] at z
    norm_num at z
  have neg : Q (-a) = 1 := by simpa [ha] using sc (-1) a
  let b : X := ⟨-a,neg,by
    intro he
    have hz : (2:ℝ) • a = 0 := by rw [two_smul]; exact (congrArg (fun v => v + a) he.symm).trans (neg_add_cancel _)
    exact an ((smul_eq_zero.mp hz).resolve_left (by norm_num))⟩
  refine ⟨b,rfl,⟨⟨⟨fun z => f z.1 z.2,?_⟩,?_,?_⟩⟩⟩
  · have cg : Continuous (fun z : I × X => g z.1 z.2) := by unfold g X; fun_prop
    exact ((((hc.comp cg).sqrt).inv₀ (fun z => (Real.sqrt_pos_of_pos
      (nz z.1 z.2)).ne')).smul cg).subtype_mk _
  · intro x
    apply Subtype.ext
    change (Real.sqrt (Q (g 0 x)))⁻¹ • g 0 x = -a
    simp [g,neg]
  · intro x
    apply Subtype.ext
    change (Real.sqrt (Q (g 1 x)))⁻¹ • g 1 x = x.val
    simp [g,x.property.1]

end

private abbrev Arc := ↥(off Complex.normSq (-1))
private abbrev Space (d : Loop) := ↥(off radiusSq (d (-1)))
private def U (d : Loop) : Set (Space d) := {x | x.val ∉ d '' disk2}
private def V (d : Loop) (e : OpenPartialHomeomorph E E) (r : ℝ) : Set (Space d) :=
  {x | x.val ∈ e.target ∧ (e.symm x.val).1 ≠ -1 ∧ ‖(e.symm x.val).2‖ < r}
private abbrev O (d : Loop) (e : OpenPartialHomeomorph E E) (r : ℝ) := U d ∩ V d e r
private lemma onArc (z : Arc) : z.val ∈ circle1 := by
  have h := z.property.1
  rw [Complex.normSq_eq_norm_sq] at h
  change ‖z.val‖ = 1
  nlinarith [norm_nonneg z.val]

private lemma contractArc :
    ∃ b : Arc, b.val = 1 ∧ (ContinuousMap.const _ b).Homotopic (ContinuousMap.id _) := by
  obtain ⟨b,hb,h⟩ := contract Complex.normSq Complex.continuous_normSq
    (fun _ hx => Complex.normSq_pos.mpr hx) (fun t x => by
      simp [Complex.normSq_eq_norm_sq,mul_pow,sq_abs]) (-1) (by simp)
  exact ⟨b,hb.trans (neg_neg _),h⟩

variable {k d : Loop} {e : OpenPartialHomeomorph E E} {r : ℝ}

private lemma space (hd : Disk k d) :
    ∃ b : Space d, (ContinuousMap.const _ b).Homotopic (ContinuousMap.id _) := by
  have p (x : E) (hx : x ≠ 0) : 0 < radiusSq x := by
    by_cases h : x.1 = 0
    · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _)
        (Complex.normSq_pos.mpr (fun a => hx (Prod.ext h a)))
    exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr h) (Complex.normSq_nonneg _)
  have c : Continuous radiusSq := (Complex.continuous_normSq.comp continuous_fst).add
    (Complex.continuous_normSq.comp continuous_snd)
  obtain ⟨b,_,h⟩ := contract radiusSq c p (fun t x => by
    simp [radiusSq,Complex.normSq_eq_norm_sq,mul_pow,sq_abs,mul_add]) (d (-1))
      ((hd.proper _ (by simp [disk2])).mpr (by simp [circle1]))
  exact ⟨b,h⟩

private def outMap (d : Loop) : C(↥(U d),↥(rim d)) :=
  ⟨fun x => ⟨⟨x.val.val,le_of_eq x.val.property.1,x.property⟩,x.val.property.1⟩,by fun_prop⟩
private def backMap (d : Loop) : C(↥(rim d),↥(U d)) :=
  ⟨fun x => ⟨⟨x.val.val,x.property,fun h => x.val.property.2
    ⟨-1,by simp [disk2],h.symm⟩⟩,x.val.property.2⟩,by fun_prop⟩

private lemma openV : IsOpen (V d e r) := by
  have op : IsOpen {p : E | p.1 ≠ -1 ∧ ‖p.2‖ < r} :=
    (isOpen_ne_fun continuous_fst continuous_const).inter (isOpen_lt continuous_snd.norm continuous_const)
  exact (e.symm.isOpen_inter_preimage op).preimage continuous_subtype_val

private lemma all (T : Tube d e r) : U d ∪ V d e r = univ := by
  apply eq_univ_of_forall
  intro x
  by_cases hy : x.val ∈ d '' disk2
  · obtain ⟨a,ha,he⟩ := hy
    have hp := source T ha (show ‖(0:ℂ)‖ < r by simpa using T.pos)
    have hz : a ≠ -1 := fun bad => x.property.2 (he.symm.trans (congrArg d bad))
    right
    change x.val ∈ e.target ∧ (e.symm x.val).1 ≠ -1 ∧ ‖(e.symm x.val).2‖ < r
    rw [← he,← T.zero a ha,e.left_inv hp]
    exact ⟨e.map_source hp,hz,by simpa using T.pos⟩
  exact Or.inl hy

private def coord (d : Loop) (e : OpenPartialHomeomorph E E) (r : ℝ) :
    C(↥(O d e r),E) :=
  ⟨fun x => e.symm x.val.val,e.symm.continuousOn.comp_continuous
    (show Continuous (fun x : ↥(O d e r) => x.val.val) by fun_prop) (fun x => x.property.2.1)⟩

variable (T : Tube d e r)
include T
private lemma baseMem (x : ↥(O d e r)) : (coord d e r x).1 ∈ off Complex.normSq (-1) := by
  have hz := (T.sphere _ (e.map_target x.property.2.1)).mp
    (by rw [e.right_inv x.property.2.1]; exact x.val.property.1)
  refine ⟨?_,x.property.2.2.1⟩
  change ‖(coord d e r x).1‖ = 1 at hz
  rw [Complex.normSq_eq_norm_sq,hz,one_pow]

private lemma fiberMem (x : ↥(O d e r)) : (coord d e r x).2 ∈ ann r := by
  refine ⟨?_,x.property.2.2.2⟩
  intro h
  have hz := (T.ball _ (e.map_target x.property.2.1)).mp
    (by rw [e.right_inv x.property.2.1]; exact le_of_eq x.val.property.1)
  have bad := (T.section_iff _ (e.map_target x.property.2.1)).mpr ⟨hz,h⟩
  rw [e.right_inv x.property.2.1] at bad
  exact x.property.1 bad

private def put (z : Arc) (w : ℂ) (hw : ‖w‖ < r) : ↥(V d e r) :=
  let hp := source T (le_of_eq (onArc z)) hw
  ⟨⟨e (z.val,w),(T.sphere _ hp).mpr (onArc z),by
    intro he
    have hm : (-1:ℂ) ∈ disk2 := by simp [disk2]
    have h' := e.injOn hp (source T hm (by simpa using T.pos)) (he.trans (T.zero _ hm).symm)
    exact z.property.2 (congrArg Prod.fst h')⟩,e.map_source hp,by
      change (e.symm (e (z.val,w))).1 ≠ -1 ∧ ‖(e.symm (e (z.val,w))).2‖ < r
      rw [e.left_inv hp]
      exact ⟨z.property.2,hw⟩⟩

private def input : C(Arc × ↥(ann r), ↥(O d e r)) where
  toFun x := ⟨(put T x.1 x.2.val x.2.property.2).val,
    fun h => x.2.property.1 ((T.section_iff _ (source T
      (le_of_eq (onArc x.1)) x.2.property.2)).mp h).2,(put T x.1 x.2.val x.2.property.2).property⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply e.continuousOn.comp_continuous
    · fun_prop
    · intro x
      exact source T (le_of_eq (onArc x.1)) x.2.property.2

private lemma pick (a : ℝ) (ha : 0 < a) (har : a < r) :
    ∃ (x : ↥(O d e r)) (t : Path x x),
      (∀ u, (t u).val.val = e (1,(a : ℂ) * angle true u)) ∧ Integral t := by
  let p : C(↥(O d e r),Arc) := ⟨fun x => ⟨(coord d e r x).1,baseMem T x⟩,by fun_prop⟩
  let q : C(↥(O d e r),ℂ) := ⟨fun x => (coord d e r x).2,by fun_prop⟩
  have e₁ (x : Arc × ↥(ann r)) : coord d e r (input T x) = (x.1.val,x.2.val) :=
    e.left_inv (source T (le_of_eq (onArc x.1)) x.2.property.2)
  have hc : Coordinates r p q (input T) := by
    refine ⟨fiberMem T,?_,?_,?_⟩
    · intro x
      exact Subtype.ext (congrArg Prod.fst (e₁ x))
    · intro x
      exact congrArg Prod.snd (e₁ x)
    · intro x
      exact Subtype.ext (Subtype.ext (e.right_inv x.property.2.1))
  obtain ⟨b,hb,bc⟩ := contractArc
  obtain ⟨x,t,ht,hp,hq⟩ := RudolphProduct.product p q _ hc b bc a ha har true
  refine ⟨x,t,?_,ht⟩
  intro u
  have eq : e.symm (t u).val.val = (1,(a : ℂ)*angle true u) :=
    Prod.ext ((congrArg Subtype.val (hp u)).trans hb) (hq u)
  rw [← eq,e.right_inv (t u).property.2.1]

private def origin : ↥disk2 := ⟨0,zZero⟩
private def spread : (ContinuousMap.const _ origin).Homotopy (ContinuousMap.id _) where
  toFun z := ⟨(z.1.val:ℂ) * z.2.val,(scaleBound _ _).trans z.2.property⟩
  continuous_toFun := by fun_prop
  map_zero_left := by intro y; apply Subtype.ext; simp [origin]
  map_one_left := by intro y; apply Subtype.ext; simp

private def link : Edge ↥disk2 := ⟨fun u => ⟨turn u,le_of_eq (Circle.norm_coe _)⟩,by fun_prop⟩

omit T in
private lemma closed : boundary1 (of link) = 0 := by
  have heq : link 1 = link 0 := Subtype.ext (congrArg (fun z : Circle => (z:ℂ))
    (turn.target.trans turn.source.symm))
  rw [boundary1,lift_apply_of,heq,sub_self]

private lemma diskFill (a : ℝ) (ha : 0 < a) (har : a < r)
    {x : ↥(O d e r)} (t : Path x x)
    (ht : ∀ u, (t u).val.val = e (1,(a : ℂ) * angle true u)) :
    ∃ y, boundary2 y = push₁ (RudolphMayer.right (U d) (V d e r)) (of t.toContinuousMap) := by
  obtain ⟨b,hb,_⟩ := contractArc
  have bound (z : ↥disk2) : ‖(a : ℂ) * z.val‖ < r := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ha.le]
    exact (mul_le_of_le_one_right ha.le z.property).trans_lt har
  let f : C(↥disk2,↥(V d e r)) := {
    toFun z := put T b ((a : ℂ) * z.val) (bound z)
    continuous_toFun := by
      apply Continuous.subtype_mk
      apply Continuous.subtype_mk
      apply e.continuousOn.comp_continuous
      · fun_prop
      · intro z
        exact source T (le_of_eq (onArc b)) (bound z) }
  have he : f.comp link = (RudolphMayer.right (U d) (V d e r)).comp t.toContinuousMap := by
    apply ContinuousMap.ext
    intro u
    apply Subtype.ext
    apply Subtype.ext
    change e (b.val,(a : ℂ) * (turn u : ℂ)) = (t u).val.val
    rw [ht,hb]
    rfl
  obtain ⟨y,hy⟩ := contract₁ origin spread (of link) closed
  exact ⟨push₂ f y,by rw [natural₂,hy]; exact congrArg of he⟩

omit T in
theorem rimIntegral : Rim_Stmt := by
  intro k d hd e r T a ha har
  obtain ⟨x,t,ht,hi⟩ := pick T a ha har
  obtain ⟨b,⟨H⟩⟩ := space hd
  have cl : IsClosed (d '' disk2) := by
    rw [image_eq_range]
    exact (RudolphSmooth.exterior k d hd).2.2.isClosed_range
  have hu : IsOpen (U d) := cl.isOpen_compl.preimage continuous_subtype_val
  have h := RudolphMayer.mayer _ _ hu openV (all T) (contract₁ b H) (contract₂ b H)
    t hi (diskFill T a ha har t ht)
  let s := t.map (RudolphMayer.left (U d) (V d e r)).continuous
  exact ⟨_,s.map (outMap d).continuous,ht,retract h (outMap d) (backMap d)
    (ContinuousMap.Homotopic.refl _) (fun _ => rfl) _ (fun _ => rfl)⟩

omit T in
theorem reflect : Reflect_Stmt := by
  intro k d hd e r T c hc hit
  let a := r / 2
  have ha := half_pos T.pos
  have har := half_lt_self T.pos
  obtain ⟨x,t,ht,hi⟩ := rimIntegral k d hd e r T a ha har
  obtain ⟨b,_,_,h⟩ := RudolphMeridian.meridian d e r T a ha har
  obtain ⟨s,hs,_,hj⟩ := h true
  let i := RudolphSmall.incl (rim d)
  have he : push₁ i (of t.toContinuousMap) = of s.toContinuousMap := by
    change of (i.comp t.toContinuousMap) = _
    exact congrArg of (ContinuousMap.ext fun u => Subtype.ext ((ht u).trans (hs u).symm))
  obtain ⟨m,y,hy⟩ := (hi.one c hc).exists
  have u := hj.one (push₁ i c) (by rw [natural₁,hc,map_zero])
  have eq : m = 0 := u.unique
    ⟨push₂ i y,by rw [natural₂,hy,map_sub,map_zsmul,he]⟩ (by simpa using hit)
  exact ⟨y,by simpa [eq] using hy⟩

omit T in
theorem longitude : Longitude_Stmt := by
  intro k d hd e r T a ha har
  have aa : ‖(a:ℂ)‖ < r := by simpa [Complex.norm_real,Real.norm_of_nonneg ha.le]
  have az : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  let f : C(↥disk2,↥(complement d)) := {
    toFun x := ⟨e (x.val,(a:ℂ)),(T.ball _ (source T x.property aa)).mpr x.property,
      fun hh => az ((T.section_iff _ (source T x.property aa)).mp hh).2⟩
    continuous_toFun := by
      apply Continuous.subtype_mk
      apply e.continuousOn.comp_continuous
      · fun_prop
      · exact fun x => source T x.property aa }
  let l : Edge ↥(rim d) := ⟨fun u => ⟨f (link u),
    (T.sphere _ (source T (link u).property aa)).mpr (Circle.norm_coe (turn u))⟩,by fun_prop⟩
  refine ⟨l,fun _ => rfl,reflect k d hd e r T _ ?_ ?_⟩
  · have he : l 1 = l 0 := Subtype.ext (congrArg f (show link 1 = link 0 from
      Subtype.ext (congrArg (fun z : Circle => (z:ℂ)) (turn.target.trans turn.source.symm))))
    rw [boundary1,lift_apply_of,he,sub_self]
  · obtain ⟨y,hy⟩ := contract₁ origin spread (of link) closed
    exact ⟨push₂ f y,by rw [natural₂,hy]; rfl⟩

end
end Frontier.RudolphRimFill
