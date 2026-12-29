module

public import Frontier.RudolphClassical7Group.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ContDiff ComplexConjugate
open Frontier.RudolphSmooth Frontier.RudolphAmbientPatch Frontier.RudolphAmbientMove
  Frontier.RudolphAmbientSum Frontier.RudolphAmbientBoost Frontier.RudolphSplice5Body
  Frontier.RudolphSplice5Choice Frontier.RudolphSplice5Coordinates Frontier.RudolphSplice5Derivative
  Frontier.RudolphSplice5Shift
open Frontier.RudolphClassical7Binary Frontier.RudolphClassical7Triple
  Frontier.RudolphClassical7Double Frontier.RudolphClassical6Shell
  Frontier.RudolphAmbientOriented
open scoped Classical
open Frontier.RudolphClassical7Monoid Frontier.RudolphClassical7Null Frontier.RudolphClassical7Stable
open Frontier.RudolphClassical6Values Frontier.RudolphClassical6Types
open Frontier.RudolphClassical7Group Frontier.RudolphImageScope
namespace Frontier.RudolphClassical7Conclusion

def IndependentTypes := LinearIndependent ℤ (value ∘ knot)

abbrev Signed_Stmt : Prop :=
  ∀ {n m : ℕ} (K : Fin n → Loop), (∀ i, Knot (K i)) →
    ∀ (idx : Fin m → Fin n) (pos : Fin m → Bool) k,
      ImageSum (List.ofFn (occurrence K idx pos)) k →
      value k = ∑ i, count idx pos i • value (K i)

abbrev Reduction_Stmt : Prop := IndependentTypes → Rudolph

abbrev Compare_Stmt : Prop :=
  (Delete ↔ Classes value) ∧ (Delete → (Rudolph ↔ IndependentTypes))

abbrev Necessary_Stmt : Prop :=
  ∀ {H : Type} [AddCommGroup H] {cl : Loop → H}, Classes cl → Delete

end Frontier.RudolphClassical7Conclusion
end

