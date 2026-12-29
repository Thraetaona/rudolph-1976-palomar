module

public import Frontier.RudolphHeightBoundary.Statements
public import Frontier.RudolphHeight.Proofs
public import Frontier.RudolphZZZZZApply.Proofs
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.EMetricSpace.Paracompact

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphHeightBoundary
open Frontier.RudolphLift Frontier.RudolphSingular Frontier.RudolphSmooth
  Frontier.RudolphSpace Frontier.RudolphTower Frontier.RudolphZHolonomy
  Frontier.RudolphRim Frontier.RudolphSmoothBoundary Frontier.RudolphTransport
  Frontier.RudolphWedge Frontier.RudolphCharacters Frontier.RudolphHeight
open Set Topology
noncomputable section
variable {X G : Type} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  [AddGroup G] [TopologicalSpace G] {x : X}

private lemma reverseHeight {π : Travel x →+ G} {W : FiberBundleCore X X G}
    (r : Regular π W) {l : G →+ ℤ} [Finite l.ker] (v : G) (hv : l v = 1)
    {h : W.TotalSpace → ℝ} (hh : Good W l h) : Both W l h := by
  let _ : Finite (-l).ker := by
    apply finite_coe_iff.mpr
    apply (finite_coe_iff.mp (inferInstance : Finite l.ker)).subset
    intro g hg
    change -l g = 0 at hg
    exact neg_eq_zero.mp hg
  refine ⟨hh,assemble r (-v) ?_ hh.1.neg ?_⟩
  · simp [hv]
  intro g y
  simp only [Pi.neg_apply,AddMonoidHom.neg_apply,hh.2.1 g y,Int.cast_neg]
  ring

private lemma finiteId : Finite (AddMonoidHom.id ℤ).ker := by
  apply finite_coe_iff.mpr
  exact (finite_singleton (0 : ℤ)).subset (fun _ ha => ha)

theorem extend : Extend_Stmt := by
  intro X _ _ _ x deg Z r A hA f hf
  let _ := finiteId
  obtain ⟨h,hh⟩ := cyclic Z r
  choose s hs using r.onto
  let u : X → ℝ := fun a => f (s a) + h (s a)
  have desc (y : Z.TotalSpace) (hy : Z.proj y ∈ A) : u (Z.proj y) = f y + h y := by
    obtain ⟨g,hg,_⟩ := r.principal y (s (Z.proj y)) (hs _).symm
    unfold u
    rw [← hg,hf.2 g y hy,hh.2.1 g y,AddMonoidHom.id_apply]
    ring
  have hu : ContinuousOn u A := by
    intro b hb
    obtain ⟨V,t,ho,hb',ht,hp⟩ := localSection r b
    have maps : MapsTo t (A ∩ V) (Z.proj ⁻¹' A) := by
      intro a ha
      change Z.proj (t a) ∈ A
      rw [hp a ha.2]
      exact ha.1
    have eq : EqOn u ((f + h) ∘ t) (A ∩ V) := by
      intro a ha
      have e := desc (t a) (maps ha)
      rw [hp a ha.2] at e
      exact e
    apply (continuousWithinAt_inter (ho.mem_nhds hb')).mp
    exact (((hf.1.add hh.1.continuousOn).comp (ht.mono inter_subset_right) maps).congr eq)
      b ⟨hb,hb'⟩
  let uA : C(A,ℝ) := ⟨A.domRestrict u,continuousOn_iff_continuous_domRestrict.mp hu⟩
  obtain ⟨w,hw⟩ := uA.exists_restrict_eq hA
  let q := h - (w ∘ Z.proj)
  have hq : Good Z (AddMonoidHom.id ℤ) q := by
    apply assemble r 1 rfl (hh.1.sub (w.continuous.comp r.cover.continuous))
    intro n y
    change h (RudolphSpace.deck Z n y) - w (Z.proj y) = h y - w (Z.proj y) - _
    rw [hh.2.1 n y]
    ring
  refine ⟨q,reverseHeight r 1 rfl hq,?_⟩
  intro y hy
  have hw' : w (Z.proj y) = u (Z.proj y) := DFunLike.congr_fun hw ⟨_,hy⟩
  change -(h y - w (Z.proj y)) = f y
  rw [hw',desc y hy]
  ring

private lemma onTower {deg : Travel x →+ ℤ} {t : Travel x} (m : Meridian deg t)
    {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} (hh : Good Z (AddMonoidHom.id ℤ) h)
    {E V : Type} [AddCommGroup E] [AddCommGroup V] [Finite E] [Finite V]
    {R : Action (Travel x) E} {U : Action (Travel x) V} {a : Travel x → E} {B : E →+ E →+ V}
    (H : Refinement deg t Z R U a B) :
    let _ := H.add
    let _ := H.top
    Both H.W H.l (h ∘ RudolphTower.forget Z H.W H.l) := by
  let _ := H.add
  let _ := H.top
  let _ : Finite H.l.ker := Finite.of_equiv (E × V) H.e.symm
  exact reverseHeight H.reg (H.π t) ((H.over t).trans m.one) (RudolphHeight.pullback m hh H)

private theorem finiteValues {P : Type} [AddGroup P] (p : ℕ) [Fact p.Prime]
    [Finite (P →+ ZMod p)] : Finite ↥(values P p) := by infer_instance

private theorem finiteCenter {p : ℕ} [Fact p.Prime] {E : Type} [AddCommGroup E]
    [Module (ZMod p) E] [Finite E] (T : E ≃ₗ[ZMod p] E) (M s : ℕ) :
    Finite ↥(center T M s) := by
  have : Finite (E →+ ZMod p) :=
    Finite.of_injective (fun f : E →+ ZMod p => (f : E → ZMod p)) DFunLike.coe_injective
  infer_instance

theorem cover : HeightCover_Stmt :=
  fun xs k d hs hd x hx _fg t ht h =>
  Exists.elim (RudolphApply.cover xs k d hs hd x hx t ht h) fun deg a =>
  Exists.elim a fun Z b =>
  Exists.elim b fun m B =>
  letI := finiteId
  Exists.elim (RudolphHeight.cyclic Z B.1) fun q hq =>
  ⟨deg,Z,m,B.1,B.2.1,q,reverseHeight B.1 1 rfl hq,fun A hA f hf =>
    Exists.elim (extend Z B.1 A hA f hf) fun u hu =>
    ⟨u,hu.1,hu.2,fun p S _pr two nz =>
      letI : Finite (deg.ker →+ ZMod p) := RudolphApply.finite deg (cls t) m
      letI : Finite ↥(values deg.ker p) := finiteValues p
      Exists.elim (B.2.2 p S two nz) fun T e =>
      Exists.elim e fun r e' =>
      Exists.elim e' fun s C =>
      letI : Finite ↥(center T (p^(2*r+1)) s) := finiteCenter T _ _
      ⟨T,r,s,C.1,C.2.1,C.2.2.1,C.2.2.2.1,
        Exists.elim C.2.2.2.2 fun U d' =>
        Exists.elim d' fun B' b' =>
        Exists.elim b' fun H rest =>
        ⟨U,B',H,onTower m hu.1.1 H,rest⟩⟩⟩⟩

end
end Frontier.RudolphHeightBoundary
