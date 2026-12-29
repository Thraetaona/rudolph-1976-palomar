module

public import Frontier.RudolphExtend9.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2200000
noncomputable section
open Set Topology Frontier.RudolphCaps5Glue Frontier.RudolphPhase
open scoped Classical

namespace Frontier.RudolphExtend9
open Frontier.RudolphPower9
variable {S T B C₀ : Type} [TopologicalSpace S] [TopologicalSpace T]
  {γ : B → C(Circle,S)} {δ : C₀ → C(Circle,T)} {p : ℕ}
  {i : C(S,T)} {j : B → C₀} {f : C(Space γ,Space δ)}

theorem body (h : Extends γ δ p i j f) (hp : 0 < p) (b : B) (z : Core) :
    f (disk γ b z) = disk δ (j b) (inside hp z) := by
  rw [← fillCore b z,h.caps,(power hp).2.2.2.2.2.1,fillCore]

theorem extend : Open_Stmt := by
  intro S T B C₀ _ _ γ δ p i j H
  obtain ⟨sur,op,_,_,border,bodyEq,_⟩ := power H.positive
  let F : Space γ → Space δ := fun x =>
    Sum.elim (fun a => base δ (i a)) (fun b => disk δ (j b.1) (inside H.positive b.2)) x.val
  have fe (b z) : F (fill γ b z) = fill δ (j b) (raise p z) := by
    by_cases h : ‖z.val‖ < 1
    · let v : Core := ⟨z.val,h⟩
      change F (fill γ b (includeCore v)) = fill δ (j b) (raise p (includeCore v))
      rw [fillCore,bodyEq,fillCore];rfl
    let v := polar z h
    change F (fill γ b (edge v)) = fill δ (j b) (raise p (edge v))
    rw [fillEdge,border,fillEdge,← H.boundary];rfl
  have contF : Continuous F := by
    rw [(quotient γ).continuous_iff,continuous_sum_dom]
    refine ⟨(closes δ).continuous.comp i.continuous,continuous_sigma_iff.mpr ?_⟩
    intro b
    change Continuous fun z => F (fill γ b z)
    simp only [fe]
    exact (cont δ _).comp (raise p).continuous
  refine ⟨⟨F,contF⟩,⟨fun _ => rfl,fe⟩,?_,?_⟩
  · rintro ⟨x|⟨k,z⟩⟩
    · obtain ⟨y,rfl⟩ := H.onto x
      exact ⟨base γ y,rfl⟩
    obtain ⟨y,hy⟩ := H.onto (δ k 1)
    obtain ⟨b,_,rfl,_⟩ := H.all _ _ _ hy
    obtain ⟨w,hw⟩ := sur (includeCore z)
    exact ⟨fill γ b w,(fe b w).trans (by rw [hw,fillCore];rfl)⟩
  intro U hu
  change IsOpen (F '' U)
  apply isOpen_coinduced.mpr
  refine isOpen_sum_iff.mpr ⟨?_,isOpen_sigma_iff.mpr ?_⟩
  · change IsOpen (base δ ⁻¹' (F '' U))
    have eq : base δ ⁻¹' (F '' U) = i '' (base γ ⁻¹' U) := by
      ext x
      constructor
      · rintro ⟨⟨a|⟨b,z⟩⟩,ha,e⟩
        · exact ⟨a,ha,(closes δ).injective e⟩
        cases e
      rintro ⟨a,ha,rfl⟩
      exact ⟨base γ a,ha,rfl⟩
    rw [eq]
    exact H.cov.isOpenMap _ (hu.preimage (closes γ).continuous)
  intro k
  change IsOpen (fill δ k ⁻¹' (F '' U))
  have eq : fill δ k ⁻¹' (F '' U) =
      ⋃ b ∈ {b | j b = k}, raise p '' (fill γ b ⁻¹' U) := by
    ext x
    constructor
    · rintro ⟨⟨a|⟨b,z⟩⟩,ha,e⟩
      · change base δ (i a) = fill δ k x at e
        unfold fill at e
        split at e
        · cases e
        next h =>
          obtain ⟨b,t,hb,ht,eq⟩ := H.all _ _ _ ((closes δ).injective e)
          refine mem_iUnion₂.mpr ⟨b,hb,edge t,?_,by rw [border,eq];rfl⟩
          change fill γ b (edge t) ∈ U
          rwa [fillEdge,ht]
      change disk δ (j b) (inside H.positive z) = fill δ k x at e
      unfold fill at e
      split at e
      next h =>
        obtain ⟨hb,hz⟩ := inject e
        refine mem_iUnion₂.mpr ⟨b,hb,includeCore z,?_,by rw [bodyEq,hz];rfl⟩
        change fill γ b (includeCore z) ∈ U
        rwa [fillCore]
      cases e
    intro hx
    obtain ⟨b,hb,w,hw,rfl⟩ := mem_iUnion₂.mp hx
    exact ⟨fill γ b w,hw,(fe b w).trans (by rw [show j b = k from hb])⟩
  rw [eq]
  exact isOpen_iUnion fun b => isOpen_iUnion fun _ => op _ (hu.preimage (cont γ b))

end Frontier.RudolphExtend9
end
