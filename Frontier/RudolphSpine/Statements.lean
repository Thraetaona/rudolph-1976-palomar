module

public import Frontier.RudolphPassage.Proofs
public import Frontier.RudolphSqueeze.Proofs
public import Frontier.RudolphBookLoops.Proofs
public import Frontier.RudolphJoint.Statements
public import Frontier.RudolphOnSheets.Statements
public import Frontier.RudolphCableChain.Statements
public import Frontier.RudolphCapPage.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphSpine
open Frontier.RudolphLift Frontier.RudolphSingular Frontier.RudolphSmooth
  Frontier.RudolphSpace Frontier.RudolphTower Frontier.RudolphZHolonomy
  Frontier.RudolphRim Frontier.RudolphSmoothBoundary Frontier.RudolphTransport
  Frontier.RudolphWedge Frontier.RudolphCharacters Frontier.RudolphHeight
  Frontier.RudolphHeightBoundary Frontier.RudolphTube Frontier.RudolphDiskGluing
  Frontier.RudolphZeroSurgery Frontier.RudolphZZNeat Frontier.RudolphFilled
  Frontier.RudolphShiftHomology Frontier.RudolphCircle Frontier.RudolphPhase Frontier.RudolphFlight
  Frontier.RudolphMonodromy Frontier.RudolphPageTower Frontier.RudolphMeridianLog
open Frontier.RudolphJoint Frontier.RudolphCapPage
open scoped Topology
noncomputable section

variable {n m p : ℕ} [Fact p.Prime] {kn : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}



/-- The selected parameter p and the actual return D determine the
common finite and real tests. Every lift identity is on these sheets. -/
def Refined (G : RudolphSmoothSigned.Diagram kn idx pos) (v : Fin n → ℤ)
    (ζ : GaloisField p 2) (rev : Equiv.Perm (RudolphXPage.Ix G.D))
    {d : Loop} {e : OpenPartialHomeomorph E E} {a : ℝ}
    (le : full d e a ⊆ K d e a) {x : ↥(complement d)} (t : Path x x)
    {deg : Travel x →+ ℤ} (Z : FiberBundleCore ↥(complement d) ↥(complement d) ℤ)
    (m : Meridian deg (cls t)) (reg : Regular deg Z) (h : Z.TotalSpace → ℝ)
    {F : Motion ↥(full d e a)} (D : Return F Z h (AddMonoidHom.id ℤ) 1 x) : Prop :=
      let E := values deg.ker p
      let α := abelian deg.ker p
      ∃ (T : E ≃ₗ[ZMod p] E) (r s : ℕ),
        let M := p^(2*r+1)
        let C := center T M s
        (∀ g, α (rotate deg (cls t) g) = T (α g)) ∧ G.S ∣ s ∧ (s : ZMod p) ≠ 0 ∧ T^(M*s) = 1 ∧
      (∃ L : RudolphPeriods.H1 Z.TotalSpace p ≃ₗ[ZMod p] Module.Dual (ZMod p) E,
        (∀ (z : RudolphPeriods.closed Z.TotalSpace p)
          (q : Path (⟨x,(0 : ℤ)⟩ : Z.TotalSpace) ⟨x,(0 : ℤ)⟩)
          (g : deg.ker), g.val = cls (q.map reg.cover.continuous) →
          L (Submodule.Quotient.mk z) (α g) = z.val q.toContinuousMap) ∧
        ∀ z : RudolphPeriods.closed Z.TotalSpace p,
          L (Submodule.Quotient.mk (RudolphPeriods.pull ⟨deck Z 1,reg.acts 1⟩ z)) =
            T.toLinearMap.dualMap (L (Submodule.Quotient.mk z))) ∧
      ∃ (U : C ≃ₗ[ZMod p] C) (B : E →+ E →+ C)
        (H : Refinement deg (cls t) Z (action deg T) (action deg U) (α ∘ strip m) B),
        let _ := H.add
        let _ := H.top
        RudolphMeasured.Known (ZMod p) le H.W H.l ∧
        RudolphMeasured.Known ℝ le H.W H.l ∧
        (
          let f := RudolphTower.forget Z H.W H.l
            let k := h ∘ f
            let u := H.π (cls t)
            ∃ (R : Return F H.W k H.l u x)
              (i : C(Slice H.W (full d e a) k,Slice Z (full d e a) h)),
              RudolphMeasured.Total ℝ le R ∧
              (∃ _ : Finite H.l.ker, RudolphPassage.Offer G v ζ rev m reg le D T r s H R i) ∧
              (RudolphOnSheets.Remaining G ζ rev le D R T (fun c => H.e.symm (0,c)) s r → ∀ i, v i = 0) ∧
              IsCoveringMap i ∧ (∀ z, (i z).val = f z.val) ∧
              (∀ y, Nonempty ((i ⁻¹' {y}) ≃ (E × C))) ∧
              Carries R.lines D.lines f 0 i ∧
              (∀ g y, i (R.act g y) = D.act (H.l g) (i y)) ∧
              (∀ y, i (R.act u y) = D.act 1 (i y)) ∧
              ∀ (n : ℕ) (g : H.l.ker) (y : Slice H.W (full d e a) k), y.val = ⟨x,g.val⟩ →
                ((R.act u)^[n] y).val =
                  ⟨x,(H.e.symm ((T^n) (H.e g).1,(U^n) (H.e g).2)).val⟩) ∧
        Module.Finite (ZMod p) (RudolphPeriods.H1 H.W.TotalSpace p) ∧
        Module.Finite ℝ (RudolphReal.H1 H.W.TotalSpace) ∧
        (∃ e : RudolphReal.H1 H.W.TotalSpace ≃ₗ[ℝ] (H.π.ker →+ ℝ),
          ∀ (z : RudolphReal.closed H.W.TotalSpace)
            (q : Path (⟨x,(0 : H.group)⟩ : H.W.TotalSpace) ⟨x,(0 : H.group)⟩)
            (g : H.π.ker), g.val = cls (q.map H.reg.cover.continuous) →
            e (Submodule.Quotient.mk z) g = z.val q.toContinuousMap) ∧
        Both H.W H.l (h ∘ RudolphTower.forget Z H.W H.l) ∧
        IsPathConnected (H.W.proj ⁻¹' K d e a) ∧ EndLaw H.W H.l (full d e a) ∧
        (∀ y ∈ H.W.proj ⁻¹' full d e a, ∀ z ∈ Z.proj ⁻¹' full d e a,
          ∃ w, RudolphTower.forget Z H.W H.l w = z ∧ JoinedIn (H.W.proj ⁻¹' full d e a) y w) ∧
        U^M = 1 ∧ (∀ u v, (B u v).val = (2 : ZMod p)⁻¹ • avg T M s u v) ∧
        (∀ g : H.l.ker, p • g = 0) ∧ EndLaw H.W H.l (rim d) ∧
        (∀ z, Nat.card (RudolphTower.forget Z H.W H.l ⁻¹' {z}) = Nat.card E * Nat.card C) ∧
        (∀ y ∈ H.W.proj ⁻¹' rim d, ∀ z ∈ Z.proj ⁻¹' rim d,
          ∃ w, RudolphTower.forget Z H.W H.l w = z ∧ JoinedIn (H.W.proj ⁻¹' rim d) y w) ∧
        ∀ l, based deg l → ∃ e : deg (word l) = 0,
          let v := H.e ⟨H.π (word l),(H.over _).trans e⟩
          v.1 = 0 ∧ v.2.val =
            ((ab (α ∘ strip m) l).map fun z => avg T M s z.1 z.2).sum

/-- Use at the tube, radius, marked loop and sign in Exterior.
No data on a covering space need be provided. -/
def Cap (G : RudolphSmoothSigned.Diagram kn idx pos) (v : Fin n → ℤ)
    (ζ : GaloisField p 2) (rev : Equiv.Perm (RudolphXPage.Ix G.D)) : Prop :=
  ∀ {d : Loop} {e : OpenPartialHomeomorph E E} {r a : ℝ},
    Tube d e r → 0 < a → a < r → ∀ (le : full d e a ⊆ K d e a)
    {x : ↥(complement d)} [AddGroup.FG (Travel x)] (t : Path x x),
    Study le t p G.S → ∀ s : Bool, (∀ u, (t u).val = e (1,(a:ℂ) * RudolphMeridian.angle s u)) →
    ∀ Q : RudolphBookGlue.Book ↥(RudolphDiskExterior.outer e a),
    let φ := Q.phase
    let F := Q.flow
    Matches s φ F →
    ∃ B : RudolphBookGlue.Book ↥(full d e a),
      let Φ := B.phase
      let M := B.flow
      RudolphBookActual.Capping Q B ∧
      Based t Φ M ∧
      ∃ P : Quot (bindRim e a φ) ≃ₜ ↥(page Φ),
        (∀ (z : ↥(page φ)) (t : ℝ),
          (M.go (t,(P (Quot.mk _ (.inl z))).val)).val.val = (F.go (t,z.val)).val) ∧
        (∀ (z : ↥disk2) (t : ℝ),
          (M.go (t,(P (Quot.mk _ (.inr z))).val)).val.val =
            e (z.val,(a:ℂ) * (orient s (cis t) : ℂ))) ∧
        (∀ z : ↥disk2, M.go (1,(P (Quot.mk _ (.inr z))).val) = (P (Quot.mk _ (.inr z))).val) ∧
      ∃ (deg : Travel x →+ ℤ) (Z : FiberBundleCore ↥(complement d) ↥(complement d) ℤ)
        (m : Meridian deg (cls t)) (reg : Regular deg Z),
        RudolphMeasured.Known (GaloisField p 2) le Z (AddMonoidHom.id ℤ) ∧
      ∃ h, Both Z (AddMonoidHom.id ℤ) h ∧ Reads x Φ Z h ∧
        (∃ i : Slice Z (full d e a) h ≃ₜ ↥(page Φ), ∀ y, (i y).val.val = Z.proj y.val) ∧
      ∃ D : Return M Z h (AddMonoidHom.id ℤ) 1 x,
        (RudolphCapCycle.Vanish ↥(page φ) → ∀ c : C₂ (Slice Z (full d e a) h),
          boundary2 c = 0 → RudolphOriented.preserves (D.act 1) c) ∧
        (RudolphBookActual.History G B →
          ∀ i, Nonempty (RudolphBookCyclic.Cut (D := B) G.D i D)) ∧
        RudolphMeasured.Total (GaloisField p 2) le D ∧ Refined G v ζ rev le t Z m reg h D

abbrev Spine_Stmt : Prop :=
  ∀ {n m p : ℕ} [Fact p.Prime] {kn : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {G : RudolphSmoothSigned.Diagram kn idx pos} {v : Fin n → ℤ}
    {ζ : GaloisField p 2} {rev : Equiv.Perm (RudolphXPage.Ix G.D)},
    RudolphLagFinish.Selected G v p ζ rev → Cap G v ζ rev

end
end Frontier.RudolphSpine
