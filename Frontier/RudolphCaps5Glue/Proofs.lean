module

public import Frontier.RudolphCaps5Glue.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphCaps5Glue
open Frontier.RudolphPhase Frontier.RudolphHelix Frontier.RudolphZSurface Frontier.RudolphYLine
  Frontier.RudolphRimAction Frontier.RudolphPlaces Frontier.RudolphEichler Set Topology
noncomputable section

variable {S B : Type} [TopologicalSpace S]

variable {γ : B → C(Circle,S)}

theorem fillCore (b : B) (z : Core) : fill γ b (includeCore z) = disk γ b z :=
  dite_eq_left z.property

theorem fillEdge (b : B) (z : Circle) : fill γ b (edge z) = base γ (γ b z) :=
  dite_eq_right (by simp [edge])

theorem onto (γ : B → C(Circle,S)) : Function.Surjective (glue γ) := by
  rintro ⟨x|⟨b,z⟩⟩
  · exact ⟨Sum.inl x,rfl⟩
  exact ⟨Sum.inr ⟨b,includeCore z⟩,fillCore _ z⟩

theorem quotient (γ : B → C(Circle,S)) : IsQuotientMap (glue γ) :=
  ⟨⟨rfl⟩,onto γ⟩

theorem seam (b : B) (U : Set S) :
    fill γ b ⁻¹' (base γ '' U) = edge '' (γ b ⁻¹' U) := by
  ext x
  constructor
  · rintro ⟨s,hs,e⟩
    unfold fill at e
    split at e
    · cases e
    next h =>
      have he : s = γ b (polar x h) := Sum.inl.inj (congrArg Space.val e)
      exact ⟨polar x h,show γ b (polar x h) ∈ U from he ▸ hs,rfl⟩
  rintro ⟨z,hz,rfl⟩
  exact ⟨γ b z,hz,(fillEdge _ z).symm⟩

theorem closes (γ : B → C(Circle,S)) : IsClosedEmbedding (base γ) := by
  have inj : Function.Injective (base γ) :=
    fun _ _ h => Sum.inl.inj (congrArg Space.val h)
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap
    ((quotient γ).continuous.comp continuous_inl) inj ?_
  intro U hU
  apply isClosed_coinduced.mpr
  refine isClosed_sum_iff.mpr ⟨?_,isClosed_sigma_iff.mpr ?_⟩
  · change IsClosed (base γ ⁻¹' (base γ '' U))
    rwa [preimage_image_eq _ inj]
  intro b
  change IsClosed (fill γ b ⁻¹' (base γ '' U))
  rw [seam]
  exact (show Continuous edge from by unfold edge; fun_prop).isClosedMap _
    (hU.preimage (γ b).continuous)

theorem cont (γ : B → C(Circle,S)) (b : B) : Continuous (fill γ b) :=
  (quotient γ).continuous.comp (continuous_inr.comp (continuous_sigmaMk (i := b)))

theorem interiorOpen : IsOpenMap includeCore := by
  intro U hU
  have eq : includeCore '' U = (Subtype.val : Disc → ℂ) ⁻¹' ((Subtype.val : Core → ℂ) '' U) := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩; exact ⟨x,hx,rfl⟩
    rintro ⟨x,hx,hz⟩
    exact ⟨x,hx,Subtype.ext hz⟩
  rw [eq]
  exact ((show IsOpen {z : ℂ | ‖z‖ < 1} from isOpen_lt continuous_norm continuous_const
    ).isOpenMap_subtype_val U hU).preimage continuous_subtype_val

theorem inject {b c : B} {z w : Core} (e : disk γ b z = disk γ c w) :
    b = c ∧ z = w :=
  Prod.mk.inj (Sum.inr.inj (congrArg Space.val e))

theorem chart (γ : B → C(Circle,S)) (b : B) : IsOpenEmbedding (disk γ b) := by
  have hc : Continuous (disk γ b) := by
    rw [show disk γ b = fill γ b ∘ includeCore from (funext (fillCore b)).symm]
    exact (cont γ b).comp (by unfold includeCore; fun_prop)
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap hc (fun _ _ eq => (inject eq).2) ?_
  intro U hU
  have eq : glue γ ⁻¹' (disk γ b '' U) =
      Sum.inr '' (Sigma.mk b '' (includeCore '' U)) := by
    ext z
    constructor
    · rintro ⟨x,hx,e⟩
      rcases z with s|⟨c,z⟩
      · cases e
      change disk γ b x = fill γ c z at e
      unfold fill at e
      split at e
      · obtain ⟨rfl,rfl⟩ := inject e
        exact ⟨_,⟨_,⟨_,hx,rfl⟩,rfl⟩,rfl⟩
      cases e
    rintro ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩
    exact ⟨x,hx,(fillCore _ _).symm⟩
  apply isOpen_coinduced.mpr
  rw [eq]
  exact isOpenMap_inr _ (isOpenMap_sigmaMk _ (interiorOpen _ hU))

theorem compact : CompactSpace Disc :=
  isCompact_iff_compactSpace.mp (show IsCompact {x : ℂ | ‖x‖ ≤ 1} by
    simpa only [Metric.closedBall,dist_zero_right] using isCompact_closedBall (0:ℂ) 1)

theorem glued : Glue_Stmt := by
  intro S B _ γ
  refine ⟨quotient γ,closes γ,fun b => ⟨chart γ b,cont γ b,fillCore b,fillEdge b⟩,?_⟩
  intro _ _
  let _ := compact
  exact Function.Surjective.compactSpace (quotient γ).continuous (onto γ)

def spin (q : Circle) (z : Disc) : Disc :=
  ⟨(q:ℂ)*z.val,by simpa [norm_mul] using z.property⟩

def app (γ : B → C(Circle,S)) (next : B → B) (u : B → Circle) (v : S → S)
    (x : Space γ) : Space γ :=
  Sum.elim (fun y => base γ (v y)) (fun t => disk γ (next t.1) (rotate (u t.1) t.2)) x.val

theorem continuity {next : B → B} {u : B → Circle} {v : S → S} (hv : Continuous v)
    (h : ∀ b z, v (γ b z) = γ (next b) (u b * z)) : Continuous (app γ next u v) := by
  refine (quotient γ).continuous_iff.mpr (continuous_sum_dom.mpr ⟨(closes γ).continuous.comp hv,
    continuous_sigma_iff.mpr ?_⟩)
  intro b
  have eq : app γ next u v ∘ fill γ b = fill γ (next b) ∘ spin (u b) := by
    funext z
    by_cases hz : ‖z.val‖ < 1
    · let t : Core := ⟨_,hz⟩
      change app γ next u v (fill γ b (includeCore t)) =
        fill γ (next b) (includeCore (rotate (u b) t))
      rw [fillCore,fillCore]
      rfl
    let t := polar z hz
    have ht : spin (u b) z = edge (u b * t) := Subtype.ext (Circle.coe_mul (u b) t).symm
    change app γ next u v (fill γ b (edge t)) = fill γ (next b) (spin (u b) z)
    rw [ht,fillEdge,fillEdge,← h]
    rfl
  change Continuous (app γ next u v ∘ fill γ b)
  rw [eq]
  exact (cont γ _).comp (by unfold spin; fun_prop)

theorem extension : Extend_Stmt := by
  intro S B _ γ m next u v pos cv per free inj cyc law
  let f := app γ next u v
  have cf : Continuous f := continuity cv law
  have iter (b : B) (n : ℕ) : ∃ q : Circle, v^[n] (γ b 1) = γ (next^[n] b) q ∧
      ∀ z, f^[n] (disk γ b z) = disk γ (next^[n] b) (rotate q z) := by
    induction n with
    | zero =>
      refine ⟨1,rfl,fun z => congrArg (disk γ b) (Subtype.ext ?_)⟩
      simp [rotate]
    | succ n ih =>
      obtain ⟨q,hq,hf⟩ := ih
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',hq,law]
      refine ⟨_,rfl,fun z => ?_⟩
      rw [Function.iterate_succ_apply',hf]
      change disk γ _ (rotate _ (rotate _ z)) = _
      apply congrArg
      apply Subtype.ext
      simp [rotate,mul_assoc]
  have cycle (x : Space γ) : f^[m] x = x := by
    rcases x with ⟨y|⟨b,z⟩⟩
    · have sm : Function.Semiconj (base γ) v f := fun _ => rfl
      exact ((sm.iterate_right m) y).symm.trans (congrArg (base γ) (per y))
    obtain ⟨q,hq,hz⟩ := iter b m
    rw [per,cyc] at hq
    rw [cyc,← inj b hq] at hz
    apply (hz z).trans
    exact congrArg (disk γ b) (Subtype.ext (by simp [rotate]))
  let w : Space γ ≃ₜ Space γ :=
    { toFun := f
      invFun := f^[m-1]
      left_inv := by intro y; rw [← Function.iterate_succ_apply f,Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1 ≤ m from pos)]; exact cycle y
      right_inv := by intro y; rw [← Function.iterate_succ_apply' f,Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1 ≤ m from pos)]; exact cycle y
      continuous_toFun := cf
      continuous_invFun := cf.iterate _ }
  have ne (b) (hb : next b = b) : u b ≠ 1 := by
    intro he
    exact free (γ b 1) (by rw [law,hb,he,one_mul])
  let put (b : {b // next b = b}) : {x // w x = x} :=
    ⟨disk γ b.val zero,by
      change disk γ (next b.val) (rotate (u b.val) zero) = _
      rw [b.property]
      exact congrArg _ (Subtype.ext (by simp [rotate,zero]))⟩
  have bij : Function.Bijective put := by
    constructor
    · intro b c e
      exact Subtype.ext (inject (congrArg Subtype.val e)).1
    rintro ⟨⟨y|⟨b,z⟩⟩,e⟩
    · exact False.elim (free y (Sum.inl.inj (congrArg Space.val e)))
    obtain ⟨hb,hz⟩ := inject (show disk γ (next b) (rotate (u b) z) = disk γ b z from e)
    have eq : z.val = 0 := by
      by_contra h
      exact ne b hb (Circle.coe_eq_one.mp (mul_right_cancel₀ h
        ((congrArg Subtype.val hz).trans (one_mul z.val).symm)))
    exact ⟨⟨b,hb⟩,Subtype.ext (congrArg (disk γ b) (Subtype.ext eq.symm))⟩
  exact ⟨w,fun _ => rfl,fun _ _ => rfl,cycle,Equiv.ofBijective put bij,
    fun b => ⟨rfl,ne _ b.property⟩⟩

end
end Frontier.RudolphCaps5Glue
