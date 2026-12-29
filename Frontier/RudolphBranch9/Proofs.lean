module

public import Frontier.RudolphBranch9.Statements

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

namespace Frontier.RudolphBranch9
open Frontier.RudolphPower9
variable {S T B C₀ : Type} [TopologicalSpace S] [TopologicalSpace T]
  {γ : B → C(Circle,S)} {δ : C₀ → C(Circle,T)} {p : ℕ}
  {i : C(S,T)} {j : B → C₀} {f : C(Space γ,Space δ)}

open Frontier.RudolphExtend9
variable [T2Space S] [Finite B]

theorem around (H : Along γ δ p i j) (h : Extends γ δ p i j f) (a : S) :
    ∃ W, IsOpen W ∧ base γ a ∈ W ∧ InjOn f W := by
  let _ := (RudolphHaus7.haus γ).2
  let _ := compact
  obtain ⟨e,ha,he⟩ := H.cov.isLocalHomeomorph a
  have sep (b : B) : ∃ V : Set Disc, IsOpen V ∧ InjOn (raise p) V ∧
      (∀ z, γ b z = a → edge z ∈ V) ∧ (∀ _ : V.Nonempty, a ∈ range (γ b)) := by
    by_cases m : a ∈ range (γ b)
    · obtain ⟨z,rfl⟩ := m
      obtain ⟨V,o,hz,inj⟩ := (power H.positive).2.2.2.1 (edge z) (Circle.coe_ne_zero _)
      refine ⟨V,o,inj,?_,fun _ => mem_range_self z⟩
      intro t ht
      have eq : (b,t) = (b,z) := H.joint ht
      rwa [show t = z from congrArg Prod.snd eq]
    refine ⟨∅,isOpen_empty,injOn_empty _,fun z hz => (m ⟨z,hz⟩).elim,?_⟩
    rintro ⟨_,h⟩;exact h.elim
  choose V op inj inc hit using sep
  let W := (base γ '' e.sourceᶜ ∪ ⋃ b, fill γ b '' (V b)ᶜ)ᶜ
  have o : IsOpen W := ((closes γ).isClosedMap _ e.open_source.isClosed_compl |>.union
    (isClosed_iUnion_of_finite fun b => (cont γ b).isClosedMap _ (op b).isClosed_compl)).isOpen_compl
  have bm (x : S) (hx : base γ x ∈ W) : x ∈ e.source := by
    by_contra bad
    exact hx (Or.inl ⟨x,bad,rfl⟩)
  have dm (b : B) (z : Core) (hz : disk γ b z ∈ W) : includeCore z ∈ V b := by
    by_contra bad
    exact hz (Or.inr (mem_iUnion.mpr ⟨b,_,bad,fillCore _ z⟩))
  refine ⟨W,o,?_,?_⟩
  · rintro (⟨x,hx,q⟩|m)
    · exact hx ((show x = a from (closes γ).injective q).symm ▸ ha)
    obtain ⟨b,z,hz,q⟩ := mem_iUnion.mp m
    unfold fill at q
    split at q
    · cases q
    next k => exact hz (inc b (polar z k) ((closes γ).injective q))
  rintro ⟨x|⟨b,z⟩⟩ hx ⟨y|⟨c,t⟩⟩ hy q
  · have eq : i x = i y := (closes δ).injective ((h.stem x).symm.trans (q.trans (h.stem y)))
    have eq' := e.injOn (bm x hx) (bm y hy) (by rw [← he];exact eq)
    exact congrArg (base γ) eq'
  · cases (h.stem x).symm.trans (q.trans (body h H.positive c t))
  · cases (body h H.positive b z).symm.trans (q.trans (h.stem y))
  have hz := dm b z hx
  have ht := dm c t hy
  obtain ⟨u,hu⟩ := hit b ⟨_,hz⟩
  obtain ⟨v,hv⟩ := hit c ⟨_,ht⟩
  have bc : b = c := congrArg Prod.fst (show (b,u) = (c,v) from H.joint (hu.trans hv.symm))
  subst c
  have eq := (inject ((body h H.positive b z).symm.trans (q.trans (body h H.positive b t)))).2
  have ee : includeCore z = includeCore t := inj b hz ht (congrArg includeCore eq)
  exact congrArg (disk γ b) (Subtype.ext (congrArg (fun z : Disc => z.val) ee))

theorem branch : Branch_Stmt := by
  intro S T B C₀ _ _ _ _ _ _ γ δ p i j H
  let _ := (RudolphHaus7.haus γ).2
  let _ := (RudolphHaus7.haus δ).2
  let _ := (glued γ).2.2.2
  obtain ⟨f,h,s,o⟩ := extend H
  have pre : f ⁻¹' Branch δ = Branch γ := by
    ext x
    constructor
    · rintro ⟨c,e⟩
      rcases x with ⟨a|⟨b,z⟩⟩
      · cases e.trans (h.stem a)
      have ez := (inject (e.trans (body h H.positive b z))).2
      have eq : z.val = 0 := by
        by_contra nz
        exact pow_ne_zero p nz (congrArg Subtype.val ez.symm)
      exact ⟨b,congrArg (disk γ b) (Subtype.ext eq.symm)⟩
    rintro ⟨b,rfl⟩
    refine ⟨j b,?_⟩
    change disk δ (j b) zero = f (disk γ b zero)
    rw [body h H.positive,(power H.positive).2.2.2.2.2.2]
  have sep (x) (hx : x ∈ f ⁻¹' (Branch δ)ᶜ) : ∃ W, IsOpen W ∧ x ∈ W ∧ InjOn f W := by
    rcases x with ⟨a|⟨b,z⟩⟩
    · exact around H h a
    have nz : z.val ≠ 0 := by
      intro ez
      apply hx
      change disk γ b z ∈ f ⁻¹' Branch δ
      rw [pre]
      exact ⟨b,congrArg (disk γ b) (Subtype.ext ez.symm)⟩
    obtain ⟨V,oV,hz,hV⟩ := RudolphTiles8.isolates H.positive _ nz
    refine ⟨disk γ b '' (Subtype.val ⁻¹' V),(chart γ b).isOpenMap _
      (oV.preimage continuous_subtype_val),⟨z,hz,rfl⟩,?_⟩
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ q
    rw [body h H.positive,body h H.positive] at q
    exact congrArg (disk γ b) (Subtype.ext (hV hu hv (congrArg Subtype.val (inject q).2)))
  have cover : IsCoveringMapOn f (Branch δ)ᶜ := by
    apply IsCoveringMapOn.of_isLocalHomeomorphOn f.continuous
    rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
    intro x hx
    obtain ⟨W,oW,hx',inj⟩ := sep x hx
    exact ⟨W,oW.mem_nhds hx',.of_continuous_injective_isOpenMap
      (f.continuous.comp continuous_subtype_val)
      (fun a b q => Subtype.ext (inj a.property b.property q)) (o.domRestrict oW)⟩
  refine ⟨f,h,s,o,?_,cover,pre⟩
  intro y
  by_cases hy : y ∈ Branch δ
  · have fin : (f ⁻¹' Branch δ).Finite := by rw [pre];exact finite_range _
    exact fin.subset (preimage_mono (singleton_subset_iff.mpr hy))
  exact (isClosed_singleton.preimage f.continuous).isCompact.finite
    (isDiscrete_iff_discreteTopology.mpr (cover y hy).1)

end Frontier.RudolphBranch9
end
