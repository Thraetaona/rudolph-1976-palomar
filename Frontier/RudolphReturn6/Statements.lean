module

public import Frontier.RudolphGerm6.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
namespace Frontier.RudolphReturn6
open Frontier.RudolphStride Frontier.RudolphMonodromy Frontier.RudolphFlight
  Frontier.RudolphBookCyclic Frontier.RudolphBookGlue Frontier.RudolphCaps5Actual
  Frontier.RudolphOnSheets Frontier.RudolphGerm6 Frontier.RudolphSplit6
  Frontier.RudolphFull6 Frontier.RudolphExamine6 Frontier.RudolphMarked5
  Frontier.RudolphTowers Frontier.RudolphCaps5Moves Frontier.RudolphYLine
  Frontier.RudolphZSurface Frontier.RudolphSingular Set Function
open scoped Classical
open Frontier.RudolphCircle Frontier.RudolphStokes Frontier.RudolphPageCups Frontier.RudolphOriented


abbrev Degree_Stmt : Prop :=
  ∀ {G : Type} [AddGroup G] (l : G →+ ℤ) {t z : G}, l t = 1 → l z = 0 →
    ∀ p r d : ℕ, l (motion p (r+1) d t z) = ↑(p^(2*(r+1)+1)*d)

abbrev Gap_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {A : Set X} {F : Book ↥A}
    {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {n : ℕ} {L : Forest n} {D : Return F.flow Z h (AddMonoidHom.id ℤ) 1 x}
    [T2Space (Slice Z A h)] {V : ∀ j, Cut (D := F) L j D} {s : ℕ}
    (_ : 0 < s) (_ : IsCompact (trim V)) (reg : Region V s (trim V))
    {Y E Q : Type} [TopologicalSpace Y] [AddCommGroup E] [AddCommGroup Q]
    {p r : ℕ} [Fact p.Prime] [Module (ZMod p) E] {T : E →ₗ[ZMod p] E}
    {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {B : Forest n} {f : (Fin n → K) →ₗ[K] M} {j : Fin n}
    {i : C(Y,Slice Z A h)} {a : Rims B (Slice Z A h)} {v : Y ≃ₜ Y}
    {P : Points B f j p s (r+1) T Q} {y : C₂ Y}
    {G : Type} [AddGroup G] {l : G →+ ℤ} {t z : G},
    l t = 1 → l z = 0 →
    Test i a v y P (trim V) (D.act (l (motion p (r+1) (B.copies j) t z))) →
    ¬ Compare i a v y P →
      (∃ b, ¬ Coordinate (reg.2.1.restrict (D.act 1) (trim V) (trim V)) b) ∨
      Missing i a v y P (trim V)

end Frontier.RudolphReturn6
end
