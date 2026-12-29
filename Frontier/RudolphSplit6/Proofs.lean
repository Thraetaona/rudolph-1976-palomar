module

public import Frontier.RudolphSplit6.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
namespace Frontier.RudolphSplit6
open Frontier.RudolphPhase Frontier.RudolphZSurface Frontier.RudolphYLine
  Frontier.RudolphEichler Frontier.RudolphCaps5Mount Frontier.RudolphCaps5Atlas
  Frontier.RudolphCaps5Moves Frontier.RudolphCaps5Glue Frontier.RudolphTowers
  Frontier.RudolphEichlerDivisors Frontier.RudolphBranches6 Frontier.RudolphAtlas6
  Set Function Topology
open scoped Classical
open Frontier.RudolphDisk6 Frontier.RudolphSurvey6
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem lift : Lift_Stmt := by
  intro X Y _ _ _ _ _ B g v i cov sc split t
  let A := i ⁻¹' B
  let j : ↥A → ↥B := fun y => ⟨i y.val,y.property⟩
  have cj : Continuous j := by unfold j; fun_prop
  obtain ⟨V,cv,fix,fin⟩ := split t
  let U := j ⁻¹' V ∩ {y : A | v^[t] y.val = y.val}
  have ct : Continuous (v^[t] ∘ (Subtype.val : A → Y)) :=
    (v.continuous.iterate t).comp continuous_subtype_val
  have inj := cov.isLocalHomeomorph.isLocallyInjective
  refine ⟨U,⟨(cv.isClosed.preimage cj).inter (isClosed_eq ct continuous_subtype_val),?_⟩,
    fun _ h => h.2,?_⟩
  · apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    obtain ⟨u,op,mem,h⟩ := inj x.val
    refine ⟨j ⁻¹' V ∩ (Subtype.val ⁻¹' u ∩ (v^[t] ∘ Subtype.val) ⁻¹' u),?_,
      (cv.isOpen.preimage cj).inter ((op.preimage continuous_subtype_val).inter (op.preimage ct)),
      hx.1,mem,?_⟩
    · intro z hz
      exact ⟨hz.1,h hz.2.2 hz.2.1 (((sc.iterate_right t) z.val).trans (fix _ hz.1))⟩
    change v^[t] x.val ∈ u
    rwa [hx.2]
  have fib (x : X) : (i ⁻¹' {x}).Finite := by
    apply (isClosed_singleton.preimage i.continuous).isCompact.finite
    rw [isDiscrete_iff_forall_mem_exists_isOpen]
    intro y hy
    obtain ⟨u,hu,mem,h⟩ := inj y
    refine ⟨u,hu,Set.Subset.antisymm (fun z hz => h hz.1 mem ?_) (singleton_subset_iff.mpr ⟨mem,hy⟩)⟩
    exact (show i z = x from hz.2).trans (show i y = x from hy).symm
  refine Set.Finite.subset (fin.preimage' (f := j) (fun x _ => ?_)) ?_
  · apply (fib x.val).of_injOn (f := (Subtype.val : A → Y)) _ Subtype.val_injective.injOn
    intro y h
    exact congrArg Subtype.val (show j y = x from h)
  rintro y ⟨hy,h⟩
  exact ⟨((sc.iterate_right t) y.val).symm.trans (congrArg i hy),fun hv => h ⟨hv,hy⟩⟩

theorem allOrNone {B : Type} {γ : B → C(Circle,X)} {V : Set X}
    (h : IsClopen V) (b : B) (z w : Circle) : γ b z ∈ V → γ b w ∈ V := by
  intro hz
  have e := (h.preimage (γ b).continuous).eq_univ ⟨z,hz⟩
  change w ∈ γ b ⁻¹' V
  rw [e]; trivial

theorem clopen : Clopen_Stmt := by
  intro X B _ γ V h
  have eq (b : B) : Sigma.mk b ⁻¹' (Sum.inr ⁻¹' (glue γ ⁻¹' fillSet γ V)) =
      {z : Disc | γ b 1 ∈ V} := by
    ext z
    change fill γ b z ∈ fillSet γ V ↔ γ b 1 ∈ V
    unfold fill
    split
    · rfl
    exact ⟨allOrNone (γ := γ) h _ _ _,allOrNone (γ := γ) h _ _ _⟩
  have cl (b : B) : IsClopen {z : Disc | γ b 1 ∈ V} := by
    by_cases e : γ b 1 ∈ V <;> simp [e,IsClopen]
  unfold IsClopen
  rw [isClosed_coinduced,isOpen_coinduced,isClosed_sum_iff,isOpen_sum_iff,
    isClosed_sigma_iff,isOpen_sigma_iff]
  exact ⟨⟨h.isClosed,fun b => (eq b).symm ▸ (cl b).isClosed⟩,
         ⟨h.isOpen,fun b => (eq b).symm ▸ (cl b).isOpen⟩⟩

variable {X Y E Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup E] [AddCommGroup Q] {p s r n : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    {T : E →ₗ[ZMod p] E} {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {L : Forest n} {f : (Fin n → K) →ₗ[K] M} {l : Fin n}
    {i : C(Y,X)} {a : Rims L X} {v : Y ≃ₜ Y} {P : Points L f l p s r T Q}
    {A : Set Y}

theorem simultaneous (D : Capped i a v A P) (t : ℕ) (k : Keys i a) :
    ∃ q : Circle, (∀ z, D.w^[t] (disk D.γ k z) =
      disk D.γ (D.frames.next^[t] k) (rotate q z)) ∧
      ∀ z, v^[t] (D.γ k z).val = (D.γ (D.frames.next^[t] k) (q*z)).val := by
  induction t with
  | zero => exact ⟨1,by simp [rotate],by simp⟩
  | succ t ih =>
    obtain ⟨q,hq,rim⟩ := ih
    refine ⟨D.frames.delta (D.frames.next^[t] k) * q,fun z => ?_,fun z => ?_⟩
    · rw [iterate_succ_apply',hq,D.discs,iterate_succ_apply']
      congr 1
      exact Subtype.ext (by simp [rotate,mul_assoc])
    rw [iterate_succ_apply',rim,D.rim,D.frames.shift,iterate_succ_apply',D.rim,mul_assoc]

theorem atBase (D : Capped i a v A P) (t : ℕ) (x : A) :
    D.w^[t] (base D.γ x) = base D.γ x ↔ v^[t] x.val = x.val := by
  have exist (t : ℕ) : ∃ y : A, D.w^[t] (base D.γ x) = base D.γ y ∧ y.val = v^[t] x.val := by
    induction t with
    | zero => exact ⟨x,rfl,rfl⟩
    | succ t ih =>
      obtain ⟨y,he,hy⟩ := ih
      rw [iterate_succ_apply',iterate_succ_apply',he,← hy]
      exact D.onBase y
  obtain ⟨y,he,hy⟩ := exist t
  rw [he,← hy,(closes D.γ).injective.eq_iff,Subtype.val_injective.eq_iff]

theorem finite : Finite_Stmt := by
  intro X Y E Q _ _ _ _ p s r n prime _ T K M _ _ _ L f l i a v P A D hs joint split
  let _ := D.finite
  have cinf : Infinite Circle := by
    constructor
    intro fin
    let _ := (Set.finite_univ (α := Circle)).isDiscrete.to_subtype
    let _ : PathConnectedSpace ↥(Set.univ : Set Circle) := isPathConnected_iff_pathConnectedSpace.mp (pathConnectedSpace_iff_univ.mp inferInstance)
    have sub := (isPreconnected_univ (α := ↥(Set.univ : Set Circle))).subsingleton
    have bad : (1 : Circle) = -1 := congrArg Subtype.val (sub
      (show (⟨1,trivial⟩ : ↥(Set.univ : Set Circle)) ∈ Set.univ from trivial)
      (show (⟨-1,trivial⟩ : ↥(Set.univ : Set Circle)) ∈ Set.univ from trivial))
    have h := congrArg (fun z : Circle => (z:ℂ)) bad
    norm_num at h
  let Bad (t : ℕ) := {x | D.w^[t] x = x ∧ ∃ y, Joined x y ∧ D.w^[t] y ≠ y}
  have few (t : ℕ) : (Bad t).Finite := by
    obtain ⟨V,cv,fix,fin⟩ := split t
    have stuck (x) (hx : x ∈ fillSet D.γ V) : D.w^[t] x = x := by
      rcases x with ⟨y|⟨k,z⟩⟩
      · exact (atBase D t y).mpr (fix y hx)
      obtain ⟨q,rot,rim⟩ := simultaneous D t k
      have eq : (D.frames.next^[t] k,q*1) = (k,1) :=
        joint (Subtype.ext ((rim 1).symm.trans (fix _ hx)))
      obtain ⟨hk,hq⟩ := Prod.mk.inj eq
      change D.w^[t] (disk D.γ k z) = disk D.γ k z
      rw [rot,hk,show q = 1 by simpa using hq]
      simp [rotate]
    have out {x} (h : x ∈ Bad t) : x ∉ fillSet D.γ V := by
      intro hx
      obtain ⟨y,join,move⟩ := h.2
      exact move (stuck y (isPathConnected_pathComponent.isConnected.isPreconnected.subset_isClopen
        (clopen D.γ V cv) ⟨x,Joined.refl x,hx⟩ join))
    apply ((fin.image (base D.γ)).union (finite_range (fun k => disk D.γ k zero))).subset
    rintro ⟨x|⟨k,z⟩⟩ h
    · exact .inl ⟨x,⟨(atBase D t x).mp h.1,out h⟩,rfl⟩
    by_cases hz : z = zero
    · subst z;exact .inr ⟨k,rfl⟩
    obtain ⟨q,rot,rim⟩ := simultaneous D t k
    obtain ⟨hk,eq⟩ := inject ((rot z).symm.trans h.1)
    have one : q = 1 := Circle.coe_injective (mul_right_cancel₀
      (show z.val ≠ 0 from fun e => hz (Subtype.ext e)) ((congrArg Subtype.val eq).trans (by simp)))
    have inj : Injective (D.γ k) := fun x y e => congrArg Prod.snd
      (show (k,x) = (k,y) from joint e)
    apply False.elim
    apply infinite_range_of_injective inj
    apply fin.subset
    rintro _ ⟨u,rfl⟩
    exact ⟨by rw [rim,hk,one,one_mul],fun hv => out h (allOrNone (γ := D.γ) cv k u 1 hv)⟩
  apply (Set.finite_iUnion (fun t : Fin (s*p) => few t.val)).subset
  intro x hx
  have fail := hx.2
  unfold RegularAt at fail
  push Not at fail
  obtain ⟨t,fix,y,join,ne⟩ := fail
  refine mem_iUnion.mpr ⟨⟨t%(s*p),Nat.mod_lt _ (Nat.mul_pos hs prime.out.pos)⟩,?_,y,join,?_⟩
  · exact ((show IsPeriodicPt D.w (s*p) x from D.order x).iterate_mod_apply t).trans fix
  exact fun h => ne (((show IsPeriodicPt D.w (s*p) y from D.order y).iterate_mod_apply t).symm.trans h)

end Frontier.RudolphSplit6
end
