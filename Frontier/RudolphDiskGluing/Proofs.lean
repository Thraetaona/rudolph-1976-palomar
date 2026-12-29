module

public import Frontier.RudolphDiskGluing.Statements
public import Frontier.RudolphDiskExterior.Proofs
public import Frontier.RudolphDiskFrame.Proofs
public import Frontier.RudolphTube.Proofs
public import Frontier.RudolphZZNeat.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphDiskGluing
open Frontier.RudolphSmooth Frontier.RudolphZZNeat Frontier.RudolphTube
  Frontier.RudolphDiskExterior Set Complex
noncomputable section

variable {d : Loop} {e : OpenPartialHomeomorph E E} {a r : ℝ} {b : Bool}

private def space (e : OpenPartialHomeomorph E E) (a : ℝ) (b : Bool) : Set E :=
  if b then frontier (exterior e a) else sphere3

private lemma hole {p : E} (hp : p ∈ e.source) :
    e p ∈ hollow e a ↔ ‖p.2‖ < a := by
  constructor
  · rintro ⟨q,⟨qs,ql⟩,eq⟩
    exact (e.injOn qs hp eq) ▸ ql
  · exact fun lt => ⟨p,⟨hp,lt⟩,rfl⟩

private lemma coord_one (pos : 0 < a) (p : Solid) :
    ‖a • p.2.val‖ = a := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos pos,show ‖p.2.val‖ = 1 from p.2.property,mul_one]

private lemma src (h : Tube d e r) (pos : 0 < a) (lt : a < r) (b : Bool) (p : Solid) :
    coord a b p ∈ e.source := by
  apply h.band
  cases b
  · refine ⟨le_of_eq p.2.property,?_⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    change ‖a • p.1.val‖ ≤ r
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos pos]
    exact (mul_le_of_le_one_right pos.le p.1.property).trans lt.le
  · refine ⟨p.1.property,?_⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (coord_one pos p).le.trans lt.le

private lemma left_mem (h : Tube d e r) (pos : 0 < a) (lt : a < r)
    (b : Bool) (x : ↥(outer e a)) : x.val ∈ space e a b := by
  cases b
  · exact x.property.1
  · change x.val ∈ frontier _
    rw [(boundary _ _ _ h _ pos lt).2.2.2.1]
    exact Or.inl x.property

private lemma right_mem (h : Tube d e r) (pos : 0 < a) (lt : a < r)
    (b : Bool) (p : Solid) : e (coord a b p) ∈ space e a b := by
  cases b
  · exact (h.sphere _ (src h pos lt false p)).mpr p.2.property
  · change e (coord a true p) ∈ frontier _
    rw [(boundary _ _ _ h _ pos lt).2.2.2.1]
    refine Or.inr ⟨coord a true p,⟨p.1.property,?_⟩,rfl⟩
    rw [Metric.mem_sphere,dist_zero_right]
    exact coord_one pos p

private lemma overlap (h : Tube d e r) (pos : 0 < a) (lt : a < r) (b : Bool)
    (p : Solid) (q : e (coord a b p) ∈ outer e a) : p.1.val ∈ circle1 := by
  cases b
  · have out := (hole (a := a) (src h pos lt false p)).not.mp q.2
    change ¬‖a • p.1.val‖ < a at out
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos pos] at out
    exact le_antisymm p.1.property
      (le_of_not_gt (fun bad => out (mul_lt_of_lt_one_right pos bad)))
  · exact (h.sphere _ (src h pos lt true p)).mp q.1

private lemma coord_inj (pos : 0 < a) (b : Bool) : Function.Injective (coord a b) := by
  intro p q eq
  cases b
  · have f : p.2.val = q.2.val := congrArg Prod.fst eq
    have g : a • p.1.val = a • q.1.val := congrArg Prod.snd eq
    exact Prod.ext (Subtype.ext (smul_right_injective ℂ pos.ne' g)) (Subtype.ext f)
  · have f : p.1.val = q.1.val := congrArg Prod.fst eq
    have g : a • p.2.val = a • q.2.val := congrArg Prod.snd eq
    exact Prod.ext (Subtype.ext f) (Subtype.ext (smul_right_injective ℂ pos.ne' g))

private lemma covers (h : Tube d e r) (pos : 0 < a) (lt : a < r) {x : E}
    (hx : x ∈ space e a b) : x ∈ outer e a ∨ ∃ p : Solid, e (coord a b p) = x := by
  cases b
  · by_cases y : x ∈ hollow e a
    · right
      obtain ⟨q,⟨qs,qn⟩,rfl⟩ := y
      have q0 := (h.sphere _ qs).mp hx
      have q1 : ‖q.2‖ < a := qn
      have inside : a⁻¹ • q.2 ∈ disk2 := by
        change ‖a⁻¹ • q.2‖ ≤ 1
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),inv_mul_le_iff₀ pos,mul_one]
        exact q1.le
      refine ⟨(⟨_,inside⟩,⟨_,q0⟩),?_⟩
      change e (q.1,a • a⁻¹ • q.2) = e q
      rw [smul_smul,mul_inv_cancel₀ pos.ne',one_smul]
    · exact Or.inl ⟨hx,y⟩
  · change x ∈ frontier (exterior e a) at hx
    obtain ⟨_,_,_,edge,_,Φ,hi⟩ := boundary _ _ _ h _ pos lt
    rw [edge] at hx
    rcases hx with old | hw
    · exact Or.inl old
    · obtain ⟨p,hp⟩ := Φ.surjective ⟨x,hw⟩
      exact Or.inr ⟨p,(hi p).symm.trans (congrArg Subtype.val hp)⟩

private lemma compact_old (h : Tube d e r) (pos : 0 < a) (lt : a < r) :
    IsCompact (outer e a) := by
  have cr : Continuous radiusSq := by unfold radiusSq; fun_prop
  have cl : IsClosed sphere3 := isClosed_eq cr continuous_const
  have eq : outer e a = exterior e a ∩ sphere3 :=
    Set.ext fun _ => ⟨fun y => ⟨⟨le_of_eq y.1,y.2⟩,y.1⟩,fun y => ⟨y.2,y.1.2⟩⟩
  rw [eq]
  exact (boundary _ _ _ h _ pos lt).2.1.inter_right cl

theorem gluing : Gluing_Stmt := by
  intro d e r h a pos lt b
  let F : Pieces e a → ↥(space e a b) :=
    Sum.elim (fun x => ⟨x.val,left_mem h pos lt b x⟩)
      (fun p => ⟨e (coord a b p),right_mem h pos lt b p⟩)
  have lift (x y : Pieces e a) (he : attach e a b x y) : F x = F y := by
    obtain ⟨u,p,_,eq,rfl,rfl⟩ := he
    exact Subtype.ext eq
  let G := Quot.lift F lift
  have cf : Continuous F := by
    apply continuous_sumElim.mpr
    refine ⟨continuous_subtype_val.subtype_mk _,?_⟩
    have cc : Continuous (coord a b) := by cases b <;> unfold coord <;> simp <;> constructor <;> fun_prop
    have ce : Continuous (e ∘ coord a b) := continuous_iff_continuousAt.mpr
      (fun p => (e.continuousAt (src h pos lt b p)).comp cc.continuousAt)
    exact ce.subtype_mk _
  have join {x : ↥(outer e a)} {p : Solid} (eq : F (.inl x) = F (.inr p)) :
      Quot.mk (attach e a b) (.inl x) = Quot.mk _ (.inr p) := by
    have ex : x.val = e (coord a b p) := congrArg Subtype.val eq
    exact Quot.sound ⟨x,p,overlap h pos lt b p (ex ▸ x.property),ex,rfl,rfl⟩
  have bij : Function.Bijective G := by
    constructor
    · intro x y eq
      obtain ⟨x,rfl⟩ := Quot.exists_rep x
      obtain ⟨y,rfl⟩ := Quot.exists_rep y
      change F x = F y at eq
      cases x with
      | inl u =>
        cases y with
        | inl v =>
          have uv : u = v := by have ev := congrArg Subtype.val eq; exact Subtype.ext ev
          rw [uv]
        | inr q => exact join eq
      | inr p =>
        cases y with
        | inl v => exact (join eq.symm).symm
        | inr q =>
          have ep := e.injOn (src h pos lt b p) (src h pos lt b q) (congrArg Subtype.val eq)
          rw [coord_inj pos b ep]
    · intro x
      rcases covers h pos lt x.property with left | ⟨p,eq⟩
      · exact ⟨Quot.mk _ (.inl ⟨_,left⟩),rfl⟩
      · exact ⟨Quot.mk _ (.inr p),Subtype.ext eq⟩
  let _ : CompactSpace ↥(outer e a) := isCompact_iff_compactSpace.mp (compact_old h pos lt)
  let _ : CompactSpace ↥disk2 := isCompact_iff_compactSpace.mp
    (by simpa [disk2,Metric.closedBall] using isCompact_closedBall (0:ℂ) 1)
  let _ : CompactSpace ↥circle1 := isCompact_iff_compactSpace.mp
    (by simpa [circle1,Metric.sphere] using isCompact_sphere (0:ℂ) 1)
  have cg : Continuous (Equiv.ofBijective G bij) := continuous_quot_lift lift cf
  exact ⟨cg.homeoOfEquivCompactToT2,fun _ => rfl,fun _ => rfl⟩

theorem disk : Disk_Stmt := by
  intro k d hd
  obtain ⟨d',n,fix⟩ := neat k d hd
  obtain ⟨B,b⟩ := RudolphDiskFrame.frame k d' n.1
  obtain ⟨e,r,h⟩ := tube _ _ n B b
  refine ⟨d',e,r,n,fun _ hz => fix _ hz,h,?_⟩
  intro a p t
  obtain ⟨_,cp,inc,_⟩ := boundary _ _ _ h a p t
  refine ⟨cp,inc,?_,gluing _ _ _ h _ p t false,gluing _ _ _ h _ p t true⟩
  rw [← n.1.rim]
  have eq (z : ↥circle1) :
      e (coord a false (⟨0,by simp [disk2]⟩,z)) = d' z.val := by
    change e (z.val,a • (0:ℂ)) = _
    rw [smul_zero,h.zero _ (le_of_eq z.property)]
  ext x
  constructor
  · rintro ⟨z,_,rfl⟩
    exact ⟨z.val,z.property,(eq z).symm⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨⟨z,hz⟩,mem_univ _,eq ⟨z,hz⟩⟩

end
end Frontier.RudolphDiskGluing
