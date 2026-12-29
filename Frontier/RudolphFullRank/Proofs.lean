module

public import Frontier.RudolphFullRank.Statements
public import Frontier.RudolphCap.Proofs
public import Frontier.RudolphDiskExterior.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphFullRank
open Frontier.RudolphSingular Frontier.RudolphCocycles Frontier.RudolphCap
  Frontier.RudolphSmooth Frontier.RudolphTube Frontier.RudolphFilled
  Frontier.RudolphDiskExterior Set
open scoped unitInterval
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def east : ↥disk2 := ⟨1,by simp [disk2]⟩

def interpolate (t : I) (z w : ↥disk2) : ↥disk2 :=
  ⟨(1-(t:ℝ)) • z.val + (t:ℝ) • w.val, by
    have cv : Convex ℝ disk2 := by
      simpa [disk2,Metric.closedBall] using convex_closedBall (0:ℂ) 1
    exact cv z.property w.property (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)⟩

@[fun_prop] lemma inter_cont :
    Continuous (fun a : I × ↥disk2 × ↥disk2 => interpolate a.1 a.2.1 a.2.2) := by
  unfold interpolate
  fun_prop

lemma start (z w : ↥disk2) : interpolate 0 z w = z :=
  Subtype.ext (by simp [interpolate])

lemma finish (z w : ↥disk2) : interpolate 1 z w = w :=
  Subtype.ext (by simp [interpolate])

lemma idle (z : ↥disk2) (t : I) : interpolate t z z = z :=
  Subtype.ext (by simp only [interpolate,← add_smul,sub_add_cancel,one_smul])

def stretch (z : ↥disk2) : ↥disk2 :=
  ⟨(max (1/2:ℝ) ‖z.val‖)⁻¹ • z.val,by
    have pos : 0 < max (1/2:ℝ) ‖z.val‖ := lt_max_of_lt_left (by norm_num)
    change ‖_‖ ≤ 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),inv_mul_le_iff₀ pos,mul_one]
    exact le_max_right _ _⟩

@[fun_prop] lemma cont_stretch : Continuous stretch := by
  have nz (z : ↥disk2) : max (1/2:ℝ) ‖z.val‖ ≠ 0 :=
    (lt_max_of_lt_left (show (0:ℝ) < 1/2 by norm_num)).ne'
  unfold stretch
  exact ((continuous_const.max continuous_subtype_val.norm).inv₀ nz |>.smul
    continuous_subtype_val).subtype_mk _

lemma stretch_fixed (z : ↥disk2) (h : ‖z.val‖ = 1) : stretch z = z := by
  apply Subtype.ext
  simp only [stretch,h,max_eq_right (show (1/2:ℝ) ≤ 1 by norm_num),inv_one,one_smul]

lemma stretch_out (z : ↥disk2) (h : 1/2 < ‖z.val‖) : ‖(stretch z).val‖ = 1 := by
  have pos : 0 < ‖z.val‖ := lt_trans (by norm_num) h
  dsimp only [stretch]
  rw [max_eq_right h.le,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),
    inv_mul_cancel₀ pos.ne']

/-- Gluing a prescribed homotopy to the identity over a closed union. -/
lemma extend {A S : Set X} (hA : IsClosed A) (hS : IsClosed S) (h : A ∪ S = univ)
    (J : C(I × ↥S,↥S)) (he : ∀ t x, x.val ∈ A → J (t,x) = x) :
    ∃ H : C(I × X,X), (∀ t x, x ∈ A → H (t,x) = x) ∧
      ∀ t (x : ↥S), H (t,x.val) = (J (t,x)).val := by
  classical
  let H := fun z : I × X => if e : z.2 ∈ S then (J (z.1,⟨z.2,e⟩)).val else z.2
  have ha (t : I) (x : X) (hx : x ∈ A) : H (t,x) = x := by
    unfold H
    split
    · rw [he _ _ hx]
    · rfl
  have hs (t : I) (x : ↥S) : H (t,x.val) = (J (t,x)).val := dite_eq_left x.property
  have ca : ContinuousOn H (Prod.snd ⁻¹' A) :=
    continuous_snd.continuousOn.congr (fun z hz => ha _ _ hz)
  have cs : ContinuousOn H (Prod.snd ⁻¹' S) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have eq : (Prod.snd ⁻¹' S).domRestrict H =
        fun z => (J (z.val.1,⟨z.val.2,z.property⟩)).val :=
      funext fun z => hs _ ⟨_,z.property⟩
    rw [eq]
    fun_prop
  have ch := ca.union_of_isClosed cs (hA.preimage continuous_snd) (hS.preimage continuous_snd)
  rw [← preimage_union,h,preimage_univ,continuousOn_univ] at ch
  exact ⟨⟨H,ch⟩,ha,hs⟩


lemma solid {A S : Set X} (hA : IsClosed A) (hS : IsClosed S) (h : A ∪ S = univ)
    (φ : ↥disk2 × ↥circle1 ≃ₜ ↥S)
    (seam : ∀ b, (φ b).val ∈ A ↔ ‖b.1.val‖ = 1) : Cap A S := by
  have seam' (x : ↥S) : x.val ∈ A ↔ ‖(φ.symm x).1.val‖ = 1 := by
    simpa using seam (φ.symm x)
  constructor
  · let J : C(I × ↥S,X) := ⟨fun z =>
      (φ (interpolate z.1 (φ.symm z.2).1 east,(φ.symm z.2).2)).val,by
        unfold interpolate
        fun_prop⟩
    refine ⟨J,?_,?_,?_⟩
    · intro x
      simp [J,start]
    · intro x
      simp only [J,ContinuousMap.coe_mk,finish]
      exact (seam _).mpr (by simp [east])
    · intro x hx
      have conn : IsPathConnected (Metric.sphere (0:ℂ) 1) :=
        isPathConnected_sphere (E := ℂ) (by rw [Complex.rank_real_complex]; norm_num) _ zero_le_one
      obtain ⟨p,hp⟩ := conn.joinedIn (φ.symm x).1.val (by
        rw [Metric.mem_sphere,dist_zero_right]; exact (seam' _).mp hx) 1 (by simp)
      have norm (t : I) : ‖p t‖ = 1 := by simpa [Metric.mem_sphere] using hp t
      let f : C(I,↥disk2) := ⟨fun t => ⟨p t,(norm t).le⟩,by fun_prop⟩
      let u : Edge ↥S := ⟨fun t => φ (f t,(φ.symm x).2),by fun_prop⟩
      have f₀ : f 0 = (φ.symm x).1 := Subtype.ext p.source
      have f₁ : f 1 = east := Subtype.ext p.target
      refine ⟨u,by simp [u,f₀],fun t => (seam _).mpr (norm t),?_⟩
      intro t
      simp [u,J,f₁,idle]
  · let J : C(I × ↥S,↥S) := ⟨fun z =>
      φ (interpolate z.1 (φ.symm z.2).1 (stretch (φ.symm z.2).1),(φ.symm z.2).2),by
        have f := φ.symm.continuous.comp (continuous_snd (X := I))
        have g := inter_cont.comp (continuous_fst.prodMk (f.fst.prodMk (cont_stretch.comp f.fst)))
        exact φ.continuous.comp (g.prodMk f.snd)⟩
    have fixed (t) (x : ↥S) (hx : x.val ∈ A) : J (t,x) = x := by
      simp [J,stretch_fixed _ ((seam' _).mp hx),idle]
    obtain ⟨H,h₁,h₂⟩ := extend hA hS h J fixed
    let C := {x : ↥S | ‖(φ.symm x).1.val‖ ≤ 1 / 2}
    have cl : IsClosed C := isClosed_le (by fun_prop) continuous_const
    let U := (Subtype.val '' C)ᶜ
    have op : IsOpen U := (hS.isClosedEmbedding_subtypeVal.isClosedMap _ cl).isOpen_compl
    have all (x : X) : x ∈ A ∨ x ∈ S := by
      change x ∈ A ∪ S
      rw [h]; trivial
    refine ⟨H,?_,U,Aᶜ,op,hA.isOpen_compl,?_,?_,?_⟩
    · intro x
      rcases all x with hx|hx
      · exact h₁ _ _ hx
      · exact (h₂ 0 ⟨x,hx⟩).trans (by simp [J,start])
    · refine eq_univ_of_forall fun x => or_iff_not_imp_left.mpr ?_
      intro hx
      obtain ⟨y,hy,rfl⟩ := not_not.mp hx
      intro bad
      have h₀ := (seam' _).mp bad
      change ‖(φ.symm y).1.val‖ ≤ 1/2 at hy
      linarith
    · intro x hx
      rcases all x with ha|hs
      · rwa [h₁ _ _ ha]
      · let y : ↥S := ⟨x,hs⟩
        have out : 1/2 < ‖(φ.symm y).1.val‖ :=
          lt_of_not_ge fun e => hx ⟨y,e,rfl⟩
        rw [show H (1,x) = (J (1,y)).val from h₂ 1 y]
        simp only [J,ContinuousMap.coe_mk,finish]
        exact (seam _).mpr (stretch_out _ out)
    · intro x hx
      let y : ↥S := ⟨x,(all x).resolve_left hx⟩
      rw [show H (1,x) = (J (1,y)).val from h₂ 1 y]
      exact (J _).property


variable {d : Loop} {e : OpenPartialHomeomorph E E} {r a : ℝ}

def put (d : Loop) (e : OpenPartialHomeomorph E E) (a : ℝ) :
    ↥(full d e a) → E := fun x => x.val.val

lemma packing (T : Tube d e r) (ha : 0 < a) (hr : a < r) :
    old d e a ⊆ full d e a ∧
      Cap (put d e a ⁻¹' outer e a) (put d e a ⁻¹' wall e a) := by
  obtain ⟨openH,compact,sub,front,_,Φ,hΦ⟩ := RudolphDiskExterior.boundary d e r T a ha hr
  have prod (x : ↥(complement d)) : x ∈ full d e a ↔ x.val ∈ outer e a ∪ wall e a := by
    change x.val ∈ frontier _ ↔ _
    rw [front]
  have subWall : wall e a ⊆ frontier (RudolphDiskExterior.exterior e a) := by
    rw [front]; exact subset_union_right
  have interiorWall := subWall.trans (compact.isClosed.frontier_subset.trans sub)
  let S := put d e a ⁻¹' wall e a
  let ψ : ↥(wall e a) ≃ₜ ↥S :=
    { toFun := fun y => ⟨⟨⟨y.val,interiorWall y.property⟩,subWall y.property⟩,y.property⟩
      invFun := fun y => ⟨y.val.val.val,y.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have cp : Continuous (put d e a) := by unfold put; fun_prop
  have cs : IsClosed (outer e a) := by
    have c : Continuous radiusSq := by unfold radiusSq; fun_prop
    exact (isClosed_eq c continuous_const).sdiff openH
  have cw : IsClosed (wall e a) := by
    have cd : IsCompact disk2 := by
      simpa [disk2,Metric.closedBall] using isCompact_closedBall (0:ℂ) 1
    refine ((cd.prod (isCompact_sphere _ a)).image_of_continuousOn (f := e) ?_).isClosed
    refine e.continuousOn.mono ?_
    intro x hx
    exact T.band ⟨hx.1,Metric.closedBall_subset_closedBall hr.le
      (Metric.sphere_subset_closedBall hx.2)⟩
  refine ⟨fun x hx => (prod x).mpr (Or.inl hx),
    solid (cs.preimage cp) (cw.preimage cp) ?_ (Φ.trans ψ) ?_⟩
  · exact eq_univ_of_forall fun x => (prod x.val).mp x.property
  · intro b
    change (Φ b).val ∈ outer e a ↔ _
    have point : (Φ b).val ∈ frontier (RudolphDiskExterior.exterior e a) :=
      subWall (Φ b).property
    have out := (compact.isClosed.frontier_subset point).2
    have src : (b.1.val,a • b.2.val) ∈ e.source := by
      refine T.band ⟨b.1.property,?_⟩
      rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ha,
        show ‖b.2.val‖ = 1 from b.2.property,mul_one]
      exact hr.le
    change ( (Φ b).val ∈ sphere3 ∧ (Φ b).val ∉ hollow e a ) ↔ _
    rw [and_iff_left out,hΦ,T.sphere _ src]
    rfl


theorem fullRank : Full_Stmt := by
  intro d e r a T ha hr Y _ p hp
  obtain ⟨incl,h⟩ := packing T ha hr
  let A := old d e a
  let B := full d e a
  let i : C(↥(p ⁻¹' A),↥(p ⁻¹' B)) :=
    ⟨fun x => ⟨x.val,incl x.property⟩,by fun_prop⟩
  refine ⟨i,fun _ => rfl,?_⟩
  intro k _
  have D (w) (hw : induced k i w = 0) : w = 0 := by
    obtain ⟨z,rfl⟩ := (coboundary k ↥(p ⁻¹' B)).mkQ_surjective w
    have he : pull i z ∈ coboundary k ↥(p ⁻¹' A) :=
      (Submodule.Quotient.mk_eq_zero _).mp hw
    obtain ⟨f,hf⟩ := he
    classical
    let g (x : ↥(p ⁻¹' B)) := if hx : p x.val ∈ A then f ⟨x.val,hx⟩ else 0
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine cap h (hp.restrictPreimage B) z ⟨g,?_⟩
    intro u hu
    let v : Edge ↥(p ⁻¹' A) := ⟨fun t => ⟨(u t).val,hu t⟩,by fun_prop⟩
    have gv (t) : g (u t) = f (v t) := dite_eq_left (show p (u t).val ∈ A from hu t)
    rw [gv,gv]
    exact hf v
  have inj : Function.Injective (induced k i) := fun w z hwz =>
    sub_eq_zero.mp (D _ (by rw [map_sub,hwz,sub_self]))
  exact ⟨inj,fun _ => Module.Finite.of_injective (induced k i) inj⟩

end
end Frontier.RudolphFullRank
