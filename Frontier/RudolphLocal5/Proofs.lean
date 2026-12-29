module

public import Frontier.RudolphLocal5.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000
noncomputable section
open Canon Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphPageCups Frontier.RudolphFlux Frontier.RudolphDual4Cap Frontier.RudolphStokes
  Frontier.RudolphDual4Coordinates Frontier.RudolphOriented FreeAddCommGroup
open scoped unitInterval
variable {X Y k : Type} [TopologicalSpace X] [TopologicalSpace Y] [Field k]

namespace Frontier.RudolphLocal5

open Set Topology

theorem cycle {R : Type} [CommRing R] {μ : TwistedChains X R 3}
    (h : chainBoundary X R 2 μ = 0) (K : Set X) : IsRelCycle ∅ K μ := by
  rw [IsRelCycle,h]
  exact zero_mem _

theorem zero : Zero_Stmt := by
  intro X _ _ _ M μ h all
  obtain ⟨v,hv⟩ := isRelNull_of_forall_singleton isCompact_univ (cycle h _) (fun x _ => all x)
    (fun K hk _ => by rw [← M.2]; exact M.1.isRelAcyclicAbove_compact hk le_rfl)
  rw [awayChains,compl_univ,twistedWithin_empty,sup_bot_eq,Submodule.mem_bot,sub_eq_zero] at hv
  exact ⟨v,hv.symm⟩

theorem nullChange {R : Type} [CommRing R] {μ : TwistedChains X ℤ 3} {K : Set X}
    (h : IsRelNull ∅ K μ) : IsRelNull ∅ K (mapCoeffs (Int.castRingHom R) 3 μ) := by
  obtain ⟨w,hw⟩ := h
  exact ⟨mapCoeffs (Int.castRingHom R) 4 w, by
    rw [← mapCoeffs_chainBoundary, ← map_sub]; exact mapCoeffs_mem_awayChains hw⟩

lemma coefficient {μ g : TwistedChains X ℤ 3} {x : X} (hg : IsLocalGenerator ∅ x g)
    {n : ℤ} (e : IsRelNull ∅ {x} (μ - n • g)) : IsRelNull ∅ {x} μ ↔ n = 0 := by
  constructor
  · intro h
    apply hg.eq_zero
    simpa using h.sub e
  rintro rfl
  simpa using e

lemma localConst [T2Space X] (M : Thick X) {μ : TwistedChains X ℤ 3}
    (h : chainBoundary X ℤ 2 μ = 0) (x : X) :
    ∀ᶠ y in 𝓝 x, IsRelNull ∅ {x} μ ↔ IsRelNull ∅ {y} μ := by
  obtain ⟨N,hn,g,_,gen⟩ := M.1.exists_nhds_isLocalGenerator x
  rw [M.2] at gen
  have hg := gen x (mem_of_mem_nhds hn)
  obtain ⟨n,e⟩ := hg.exists_smul μ (cycle h _)
  obtain ⟨U,op,hx,he⟩ := e.exists_isOpen
  filter_upwards [hn,op.mem_nhds (singleton_subset_iff.mp hx)] with y hy yu
  exact (coefficient hg e).trans (coefficient (gen y hy) (he.mono (singleton_subset_iff.mpr yu))).symm

theorem generator : Generator_Stmt := by
  intro X _ _ M μ h x nx
  obtain ⟨N,hn,g,_,gen⟩ := M.1.exists_nhds_isLocalGenerator x
  have hg := gen x (mem_of_mem_nhds hn)
  have gr := M.1.mapCoeffs_isLocalGenerator (R := ℝ) hg
  rw [M.2] at gr hg
  obtain ⟨n,e⟩ := hg.exists_smul μ (cycle h _)
  have nz : n ≠ 0 := mt (coefficient hg e).mpr nx
  refine ⟨?_,?_,?_⟩
  · have hnr : (n:ℝ) ≠ 0 := by exact_mod_cast nz
    have d := nullChange (R := ℝ) e
    rw [map_sub,map_smulₛₗ,Int.coe_castRingHom] at d
    have gg : IsLocalGenerator ∅ x ((n:ℝ) • mapCoeffs (Int.castRingHom ℝ) 3 g) := by
      refine ⟨?_,?_,?_⟩
      · rw [IsRelCycle,map_smul]
        exact Submodule.smul_mem _ _ gr.isRelCycle
      · intro c hc
        obtain ⟨a,ha⟩ := gr.exists_smul c hc
        exact ⟨a / (n:ℝ),by rw [smul_smul,div_mul_cancel₀ a hnr];exact ha⟩
      intro a ha
      rw [smul_smul] at ha
      exact (mul_eq_zero.mp (gr.eq_zero _ ha)).resolve_right hnr
    exact gg.of_isRelNull_sub (by simpa using d.smul (-1))
  · intro a ne ha
    have u := ha.sub (e.smul a)
    rw [smul_sub,sub_sub_cancel,smul_smul] at u
    exact mul_ne_zero ne nz (hg.eq_zero _ u)
  rintro y ⟨p⟩
  have eq := (isPreconnected_range p.continuous).induction₂
    (fun u v => IsRelNull ∅ {u} μ ↔ IsRelNull ∅ {v} μ)
    (fun a _ => (localConst M h a).filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ ab bc => ab.trans bc) (fun _ _ _ _ ab => ab.symm)
    (show x ∈ range p from ⟨0,p.source⟩) (show y ∈ range p from ⟨1,p.target⟩)
  exact mt eq.mpr nx

end Frontier.RudolphLocal5
end
