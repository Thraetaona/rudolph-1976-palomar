module

public import Frontier.RudolphSense8F.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2200000

noncomputable section
open Frontier.RudolphModel5
open Canon Set Topology FreeAddCommGroup
open scoped unitInterval
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphPageCups Frontier.RudolphDual4Coordinates Frontier.RudolphOriented
  Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphLocal6
  Frontier.RudolphDeck5 Frontier.RudolphLiftSum Frontier.RudolphCaps5Glue
  Frontier.RudolphCohom6Radial Frontier.RudolphCohom6Restrict
  Frontier.RudolphCohom6Collar Frontier.RudolphCohom6Blocks
  Frontier.RudolphPatch7 Frontier.RudolphAcross7 Frontier.RudolphRetain7
namespace Frontier.RudolphSense8F

variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y]


open Frontier.RudolphTowers Frontier.RudolphBookAnnuli Frontier.RudolphBookCyclic
  Frontier.RudolphBookLoops Frontier.RudolphBookGlue Frontier.RudolphMonodromy
  Frontier.RudolphPhase Frontier.RudolphCaps5Actual Frontier.RudolphFlight

variable {A : Set X} {F : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {n : ℕ} {D : Forest n} {R : Return F.flow Z h (AddMonoidHom.id ℤ) 1 x}

open Frontier.RudolphSense8B Frontier.RudolphSense8E Frontier.RudolphActual7
open Frontier.RudolphCohom6Disks

private lemma excluded {S : Set Y} {γ : B → C(Circle,↥S)}
    (bd : Banded S γ) (b : B) (z : Circle) : (γ b z).val ∉ interior S := by
  let _ : TopologicalSpace B := ⊥
  obtain ⟨s⟩ := bd
  let f : C(I,Y) := ⟨fun t => s.e ((b,z),t),by fun_prop⟩
  let U := f ⁻¹' interior S
  have sub : U ⊆ {0} := fun t ht => (s.enters _ t).mp
    (interior_subset (show f t ∈ interior S from ht))
  have cl : IsClopen U :=
    ⟨((Set.finite_singleton _).subset sub).isClosed,isOpen_interior.preimage f.continuous⟩
  intro h
  have mem : (0:I) ∈ U := by
    change s.e ((b,z),0) ∈ interior S
    rwa [s.start]
  have full : (1:I) ∈ U := (cl.eq_univ ⟨0,mem⟩).symm ▸ mem_univ _
  exact one_ne_zero (show (1:I) = 0 from sub full)

theorem disks : Disks_Stmt := by
  rintro Y B _ _ S γ bd u v r ⟨g,hg⟩
  let W := (base γ) '' {x | x.val ∈ interior S}
  have miss (b : B) (z : Disc) : face γ b z ∉ W := by
    rintro ⟨x,hx,e⟩
    change base γ x = RudolphCaps5Glue.fill γ b z at e
    unfold RudolphCaps5Glue.fill at e
    split at e
    · cases e
    next h =>
      have eq : x = γ b (polar z h) := (closes γ).injective e
      rw [eq] at hx
      exact excluded bd _ _ hx
  let f (b : B) : C(Disc,↥(Wᶜ : Set (Space γ))) :=
    ⟨fun z => ⟨face γ b z,miss b z⟩,by fun_prop⟩
  refine ⟨∑ b, push₂ (f b) (v b),g,?_⟩
  have same (b : B) : push₂ (inc Wᶜ) (push₂ (f b) (v b)) =
      push₂ (face γ b) (v b) := by rw [RudolphDeck5.comp];rfl
  change _ = push₂ (inc Wᶜ) _ + _
  simp only [map_sum,same,← hg,capped]
  abel

theorem cuts : Cuts_Stmt := by
  intro X _ A F Z h x n D R V node Y G B _ _ _ _ _ _ _ p T pr th L a ca es U γ bd C J d ω M
    cd rt w u v hw hu r cr hr
  obtain ⟨ne,_,make⟩ := cylinders V node
  obtain ⟨b,hb⟩ := make w hw
  exact RudolphSense8D.compare pr th L a ca es ne C J M cd rt u b (by rw [hb]; exact hu)
    r cr (disks bd u v r hr)

end Frontier.RudolphSense8F
end
