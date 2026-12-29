module

public import Frontier.RudolphZZSingular.Statements
public import Frontier.RudolphZHolonomy.Proofs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphSingular
open scoped unitInterval
open FreeAddCommGroup Frontier.RudolphXChains Frontier.RudolphLift Frontier.RudolphZHolonomy
noncomputable section

private def gap (s t : I) : ℝ := (s : ℝ) * min (t : ℝ) (1-t)

private theorem bounds (s t : I) :
    0 ≤ gap s t ∧ gap s t ≤ (t : ℝ) ∧ gap s t ≤ 1-(t:ℝ) := by
  have h := le_min (unitInterval.nonneg t) (sub_nonneg.mpr (unitInterval.le_one t))
  have u : gap s t ≤ _ := mul_le_of_le_one_left h (unitInterval.le_one s)
  exact ⟨mul_nonneg (unitInterval.nonneg s) h, u.trans (min_le_left ..),u.trans (min_le_right ..)⟩

/-- Sweep from diagonal to broken edge, collapsing exactly two sides. -/
private def sweep : C(I × I, Δ2) where
  toFun z :=
    let t := (z.2 : ℝ)
    let g := gap z.1 z.2
    have b := bounds z.1 z.2
    ⟨(⟨t+g,add_nonneg (unitInterval.nonneg _) b.1,by dsimp [t,g]; linarith [b.2.2]⟩,
      ⟨t-g,sub_nonneg.mpr b.2.1,(sub_le_self _ b.1).trans (unitInterval.le_one _)⟩),
      show t-g ≤ t+g by dsimp [g]; linarith [b.1]⟩
  continuous_toFun := by dsimp [gap]; fun_prop

private theorem onto : Function.Surjective sweep := by
  rintro ⟨⟨x,y⟩,h⟩
  change (y:ℝ) ≤ x at h
  let t : I := ⟨((x:ℝ)+y)/2, by
    constructor <;> linarith [unitInterval.nonneg x,unitInterval.le_one x,
      unitInterval.nonneg y,unitInterval.le_one y]⟩
  let m := min (t:ℝ) (1-t)
  have hm : ((x:ℝ)-y)/2 ≤ m := by
    apply le_min <;> dsimp [t] <;> linarith [unitInterval.nonneg y,unitInterval.le_one x]
  obtain ⟨s,hs⟩ : ∃ s : I, gap s t = ((x:ℝ)-y)/2 := by
    by_cases e : m = 0
    · refine ⟨0,?_⟩
      change (0:ℝ)*m = _
      rw [zero_mul]
      linarith
    have pos : 0 < m := lt_of_le_of_ne (by linarith) (Ne.symm e)
    refine ⟨⟨((x:ℝ)-y)/2/m, div_nonneg (by linarith) pos.le,
      (div_le_one pos).mpr hm⟩,div_mul_cancel₀ _ e⟩
  refine ⟨(s,t),Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))⟩
  · change (t:ℝ) + gap s t = x
    rw [hs]
    dsimp [t]; ring
  · change (t:ℝ) - gap s t = y
    rw [hs]
    dsimp [t]; ring

variable {X : Type} [TopologicalSpace X] {x y z : X}

private theorem descends {p q : Path x y} (F : p.Homotopy q) :
    ∃ f : Tri X, ∀ u, f (sweep u) = F u := by
  have same (u v : I × I) (h : sweep u = sweep v) : F u = F v := by
    obtain ⟨s,t⟩ := u
    obtain ⟨r,a⟩ := v
    have h₁ : (t:ℝ) + gap s t = (a:ℝ) + gap r a :=
      congrArg (fun w : Δ2 => (w.val.1:ℝ)) h
    have h₂ : (t:ℝ) - gap s t = (a:ℝ) - gap r a :=
      congrArg (fun w : Δ2 => (w.val.2:ℝ)) h
    have eq : t = a := Subtype.ext (by linarith)
    subst a
    have e : gap s t = gap r t := by linarith
    rcases (unitInterval.nonneg t).eq_or_lt with ht|ht
    · have et : t = 0 := Subtype.ext ht.symm
      subst t; rw [Path.Homotopy.source,Path.Homotopy.source]
    rcases (unitInterval.le_one t).eq_or_lt with ht'|ht'
    · have et : t = 1 := Subtype.ext ht'
      subst t; rw [Path.Homotopy.target,Path.Homotopy.target]
    have es : s = r := Subtype.ext (mul_right_cancel₀
      (ne_of_gt (lt_min ht (sub_pos.mpr ht'))) e)
    rw [es]
  obtain ⟨g,hg⟩ := onto.hasRightInverse
  let f : Δ2 → X := fun z => F (g z)
  have e (u : I × I) : f (sweep u) = F u := same _ _ (hg _)
  refine ⟨⟨f,?_⟩,e⟩
  apply (sweep.continuous.isClosedMap.isQuotientMap sweep.continuous onto).continuous_iff.mpr
  rw [show f ∘ sweep = ⇑F from funext e]
  exact F.continuous

private theorem diagonal (t : I) : sweep (0,t) = ⟨(t,t),le_rfl⟩ := by
  apply Subtype.ext
  apply Prod.ext <;> apply Subtype.ext <;> simp [sweep,gap]

private theorem start (s : I) : sweep (s,0) = ⟨(0,0),le_rfl⟩ := by
  apply Subtype.ext
  apply Prod.ext <;> apply Subtype.ext <;> simp [sweep,gap]

private theorem finish (s : I) : sweep (s,1) = ⟨(1,1),le_rfl⟩ := by
  apply Subtype.ext
  apply Prod.ext <;> apply Subtype.ext <;> simp [sweep,gap]

private theorem first (t : I) :
    sweep (1,⟨(t:ℝ)/2, by constructor <;> linarith [t.2.1,t.2.2]⟩) = ⟨(t,0),bot_le⟩ := by
  apply Subtype.ext
  apply Prod.ext <;> apply Subtype.ext <;>
    simp [sweep,gap,min_eq_left (show (t:ℝ)/2 ≤ 1-(t:ℝ)/2 by linarith [t.2.2])]

private theorem second (t : I) :
    sweep (1,⟨((t:ℝ)+1)/2, by constructor <;> linarith [t.2.1,t.2.2]⟩) = ⟨(1,t),le_top⟩ := by
  apply Subtype.ext
  apply Prod.ext <;> apply Subtype.ext <;>
    simp [sweep,gap,min_eq_right (show 1-((t:ℝ)+1)/2 ≤ ((t:ℝ)+1)/2 by linarith [t.2.1])]
  ring

private theorem broken (f : Tri X) (p : Path x y) (q : Path y z)
    (hp : e01 f = p.toContinuousMap) (hq : e12 f = q.toContinuousMap) (t : I) :
    (p.trans q) t = f (sweep (1,t)) := by
  rw [Path.trans_apply]
  split
  · next h =>
      let u : I := ⟨2*(t:ℝ), by constructor <;> linarith [t.2.1]⟩
      change p.toContinuousMap u = _
      rw [← hp]
      change f ⟨(u,0),bot_le⟩ = _
      rw [← first]
      congr 2
      refine Prod.ext rfl ?_
      apply Subtype.ext
      dsimp [u]; ring
  · next h =>
      let u : I := ⟨2*(t:ℝ)-1, by constructor <;> linarith [t.2.2]⟩
      change q.toContinuousMap u = _
      rw [← hq]
      change f ⟨(1,u),le_top⟩ = _
      rw [← second]
      congr 2
      refine Prod.ext rfl ?_
      apply Subtype.ext
      dsimp [u]; ring

theorem fill : Fill_Stmt := by
  intro Y _ x y z p q r
  constructor
  · intro h
    obtain ⟨F⟩ := h.symm
    obtain ⟨f,hf⟩ := descends F
    have he (t : I) : f (sweep (1,t)) = (p.trans q) t := by
      rw [hf]
      exact congrArg (fun a : Path x z => a t) F.eval_one
    refine ⟨f,?_ ,?_,?_⟩
    · ext t
      change f ⟨(t,0),bot_le⟩ = p t
      rw [← first,he,Path.trans_apply,dite_eq_left (by dsimp; linarith [t.2.2])]
      congr 1
      apply Subtype.ext
      dsimp; ring
    · ext t
      change f ⟨(1,t),le_top⟩ = q t
      by_cases ht : t = 0
      · subst t
        change f ⟨(1,0),bot_le⟩ = q 0
        rw [← first,he,Path.trans_apply,dite_eq_left (by simp),q.source]
        convert p.target using 2
        apply Subtype.ext
        simp
      rw [← second,he,Path.trans_apply,dite_eq_right (by
        have ht' : 0 < (t:ℝ) := lt_of_le_of_ne t.2.1 (fun e => ht (Subtype.ext e.symm))
        dsimp; linarith)]
      congr 1
      apply Subtype.ext
      dsimp; ring
    · ext t
      change f ⟨(t,t),le_rfl⟩ = r t
      rw [← diagonal,hf]
      exact congrArg (fun a : Path x z => a t) F.eval_zero
  · rintro ⟨f,hp,hq,hr⟩
    apply Path.Homotopic.symm
    exact ⟨{
      toFun := fun u => f (sweep u)
      continuous_toFun := by fun_prop
      map_zero_left := fun t => by rw [diagonal]; exact DFunLike.congr_fun hr t
      map_one_left := fun t => (broken f p q hp hq t).symm
      prop' := fun s t ht => by
        change f (sweep (s,t)) = r.toContinuousMap t
        rcases ht with rfl | ht
        · rw [start]; exact DFunLike.congr_fun hr 0
        · change t = 1 at ht
          subst t; rw [finish]; exact DFunLike.congr_fun hr 1 }⟩

variable {b : X}

private theorem asPaths (s : ∀ a : X, Path b a) (p : Path x y) :
    label s p.toContinuousMap = cls (((s x).trans p).trans (s y).symm) := by
  cases p with
  | mk f a c => subst x; subst y; rfl

private theorem edgeClass (s : ∀ a : X, Path b a) (h : s b = Path.refl b)
    (p : Path b b) : label s p.toContinuousMap = cls p := by
  rw [asPaths,h]
  unfold cls
  change Additive.ofMul (MulOpposite.op (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk _))) = _
  rw [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_refl,Path.Homotopic.Quotient.refl_trans]
  change Additive.ofMul (MulOpposite.op (FundamentalGroup.fromPath
    ((Path.Homotopic.Quotient.mk p).trans (.refl b)))) = _
  rw [Path.Homotopic.Quotient.trans_refl]

private theorem labAdd (s : ∀ a : X, Path b a) (p : Path x y) (q : Path y z)
    (r : Path x z) (e : (p.trans q).Homotopic r) :
    label s p.toContinuousMap + label s q.toContinuousMap = label s r.toContinuousMap := by
  rw [asPaths,asPaths,asPaths]
  let L := ((s x).trans p).trans (s y).symm
  let K := ((s y).trans q).trans (s z).symm
  let M := ((s x).trans r).trans (s z).symm
  suffices h : Path.Homotopic.Quotient.mk (L.trans K) = Path.Homotopic.Quotient.mk M from
    congrArg (fun w => Additive.ofMul (MulOpposite.op (FundamentalGroup.fromPath w))) h
  have eq := Path.Homotopic.Quotient.eq.mpr e
  dsimp [L,K,M]
  rw [← eq]
  simp only [Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (s y)).symm,
    Path.Homotopic.Quotient.symm_trans,Path.Homotopic.Quotient.refl_trans]

private theorem faceLaw (s : ∀ a : X, Path b a) (f : Tri X) :
    label s (e01 f) + label s (e12 f) = label s (e02 f) :=
  labAdd s (raw (e01 f)) (raw (e12 f)) (raw (e02 f))
    ((fill _ _ _).mpr ⟨f,rfl,rfl,rfl⟩)

private theorem disks (r : Travel b → Path b b) (hr : ∀ g, cls (r g) = g) (g h : Travel b) :
    ∃ f : Tri X, e01 f = (r g).toContinuousMap ∧ e12 f = (r h).toContinuousMap ∧
      e02 f = (r (g+h)).toContinuousMap := by
  apply (fill _ _ _).mp
  apply Path.Homotopic.Quotient.exact
  have eq : cls ((r g).trans (r h)) = cls (r (g+h)) := by
    change cls (r g) + cls (r h) = _
    rw [hr,hr,hr]
  exact congrArg (fun a : Travel b => a.toMul.unop.toPath) eq

private theorem chooseLoops (t : Path b b) :
    ∃ r : Travel b → Path b b, r (cls t) = t ∧ ∀ g, cls (r g) = g := by
  classical
  have sur (g : Travel b) : ∃ p, cls p = g := by
    obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective g.toMul.unop.toPath
    exact ⟨p,congrArg (fun w => Additive.ofMul (MulOpposite.op (FundamentalGroup.fromPath w))) hp⟩
  refine ⟨fun g => if g = cls t then t else (sur g).choose,by simp,?_⟩
  intro g
  dsimp
  split
  · next h => exact h.symm
  · exact (sur g).choose_spec

theorem realize : Realize_Stmt := by
  intro Y _ _ x t H
  classical
  let s (a : Y) : Path x a :=
    if h : a = x then (Path.refl x).cast rfl h else PathConnectedSpace.somePath x a
  have sb : s x = Path.refl x := by simp [s]
  obtain ⟨r,rt,hr⟩ := chooseLoops t
  let e (g : Travel x) := of (r g).toContinuousMap
  have cycles (g : Travel x) : boundary1 (e g) = 0 := by
    unfold e
    rw [boundary1,lift_apply_of]
    exact sub_eq_zero.mpr (congrArg of ((r g).target.trans (r g).source.symm))
  have uniq (g : Travel x) := H.one (e g) (cycles g)
  let d (g : Travel x) := (uniq g).exists.choose
  have hd (g : Travel x) : ∃ y, boundary2 y = e g - d g • of t.toContinuousMap :=
    (uniq g).exists.choose_spec
  have law (g h : Travel x) : d (g+h) = d g + d h := by
    apply (uniq (g+h)).unique (hd (g+h))
    obtain ⟨u,hu⟩ := hd g
    obtain ⟨v,hv⟩ := hd h
    obtain ⟨f,h₁,h₂,h₃⟩ := disks r hr g h
    have hf : boundary2 (of f) = e g + e h - e (g+h) := by
      rw [boundary2,lift_apply_of,h₁,h₂,h₃]
    refine ⟨u+v-of f,?_⟩
    rw [map_sub,map_add,hu,hv,hf,add_smul]
    abel
  let deg := AddMonoidHom.mk' d law
  refine ⟨s,r,deg,sb,rt,hr,fun g => (edgeClass s sb (r g)).trans (hr g),faceLaw s,
    fun _ => ⟨rfl,rfl,rfl,rfl,rfl⟩,disks r hr,?_,?_,H.two⟩
  · apply (uniq (cls t)).unique (hd _)
    exact ⟨0,by simp [e,rt]⟩
  · intro g
    change ∃ y, boundary2 y = e g - d g • of (r (cls t)).toContinuousMap
    rw [rt]; exact hd g

theorem epimorphism : Epimorphism_Stmt := by
  intro Y _ _ x t H
  obtain ⟨s,r,deg,_,_,_,h⟩ := realize t H
  obtain ⟨m,z⟩ := exterior _ _ _ h
  exact ⟨deg,m,z,fun R U δ n a B => deck _ _ _ R U δ n a B h⟩

end
end Frontier.RudolphSingular
