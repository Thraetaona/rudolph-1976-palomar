module

public import Frontier.RudolphFull6.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
namespace Frontier.RudolphFull6
open Frontier.RudolphPhase Frontier.RudolphZSurface Frontier.RudolphYLine
  Frontier.RudolphEichler Frontier.RudolphCaps5Mount Frontier.RudolphCaps5Atlas
  Frontier.RudolphCaps5Moves Frontier.RudolphCaps5Glue Frontier.RudolphTowers
  Frontier.RudolphEichlerDivisors Frontier.RudolphBranches6 Frontier.RudolphAtlas6
  Set Function Topology
open scoped Classical
open Frontier.RudolphDisk6 Frontier.RudolphSurvey6
open Frontier.RudolphList6 Frontier.RudolphXHodge
open Frontier.RudolphMark6 Frontier.RudolphSplit6 Frontier.RudolphCohom6Cup
  Frontier.RudolphCohom6Collar Frontier.RudolphCohom6Restrict Frontier.RudolphLocal6
  Frontier.RudolphLocal5 Frontier.RudolphReduce5 Frontier.RudolphMarked5
  Frontier.RudolphModel5 Frontier.RudolphSingular Frontier.RudolphPageH1
  Frontier.RudolphStokes Frontier.RudolphOriented Frontier.RudolphPageCups
open Frontier.RudolphCircle Frontier.RudolphCohom6Radial Frontier.RudolphDual4Coordinates
open Frontier.RudolphExamine6 Frontier.RudolphCohom6Blocks Frontier.RudolphCohom6Parts

variable {X Y E Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup E] [AddCommGroup Q] {p s r n : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    {T : E →ₗ[ZMod p] E} {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {L : Forest n} {f : (Fin n → K) →ₗ[K] M} {l : Fin n}
    {i : C(Y,X)} {a : Rims L X} {v : Y ≃ₜ Y} {P : Points L f l p s r T Q}
     {y : C₂ Y} {A : Set X} {g : X → X}
open Frontier.RudolphFrame6 Frontier.RudolphFailure6

theorem complete : Complete_Stmt := by
  intro Z _ w fin S off
  have finiteR : (Relevant w).Finite := by
    apply (fin.image ZerothHomotopy.mk).union
    apply S.finite_toSet.subset
    intro q h
    by_contra no
    have un := off q no
    obtain ⟨x,y,ne⟩ := h.2.exists_pair_ne
    exact ne (un.elim _ _)
  have inv (q : ZerothHomotopy Z) (hq : q ∈ Relevant w) : RudolphCohom6Parts.next w q = q := by
    rcases hq with ⟨x,hx,rfl⟩|h
    · exact (ZerothHomotopy.sound hx.1.some).symm
    exact h.1
  let _ := finiteR.fintype
  let f := (Fintype.equivFin ↥(Relevant w)).symm
  choose root eq using fun j => ZerothHomotopy.mk_surjective (f j).val
  have fix (j) : Joined (root j) (w (root j)) := by
    have join {x y : Z} (h : ZerothHomotopy.mk x = ZerothHomotopy.mk y) : Joined x y := Quotient.exact h
    apply join
    change ZerothHomotopy.mk (root j) = RudolphCohom6Parts.next w (ZerothHomotopy.mk (root j))
    rw [eq,inv _ (f j).property]
  have inj (i j) (h : Joined (root i) (root j)) : i = j :=
    f.injective (Subtype.ext ((eq i).symm.trans ((ZerothHomotopy.sound h.some).trans (eq j))))
  have onto (q) (hq : q ∈ Relevant w) : ∃ j, ZerothHomotopy.mk (root j) = q := by
    obtain ⟨j,h⟩ := f.surjective ⟨q,hq⟩
    exact ⟨j,(eq j).trans (congrArg Subtype.val h)⟩
  have full (x) (hx : x ∈ exceptional w) : ∃ j, Joined (root j) x := by
    obtain ⟨j,h⟩ := onto _ (Or.inl ⟨x,hx,rfl⟩)
    exact ⟨j,Quotient.exact h⟩
  refine ⟨⟨_,root,fix,inj,full⟩,Set.ext fun q => ⟨?_,onto q⟩⟩
  rintro ⟨j,rfl⟩
  change ZerothHomotopy.mk (root j) ∈ Relevant w
  rw [eq]
  exact (f j).property

theorem missing : Missing_Stmt := by
  intro X Y E Q topX topY ae aq p s r n prime me T K M fk am mm L f l i a v P y A g t bad split
  obtain ⟨D,C,d,η,B,cl,pa,rd,nd,loc,off,act,roster,neg⟩ := failure t bad
  obtain ⟨fin,_,ls⟩ := roster split
  obtain ⟨I,hi⟩ := complete _ fin B.finite off
  refine ⟨D,C,d,η,B,cl,pa,rd,nd,loc,off,act,fin,I,hi,?_⟩
  intro θ
  obtain ⟨R,use⟩ := ls I θ
  exact ⟨R,use,fun H _ => ⟨fun F => neg ⟨I,R,H,frame F⟩⟩⟩

end Frontier.RudolphFull6
end
