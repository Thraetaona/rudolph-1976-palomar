module

public import Frontier.RudolphSurface6LGraph.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1400000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphZHolonomy
open scoped Classical unitInterval
namespace Frontier.RudolphSurface6LGraph

open Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphPhase
  Frontier.RudolphBookAnnuli Frontier.RudolphBookCyclic Frontier.RudolphBookLoops
  Frontier.RudolphTowers Frontier.RudolphBookGlue Frontier.RudolphMonodromy
  Frontier.RudolphHandles5Socket Frontier.RudolphHandle4Bridge
open Set Complex Frontier.RudolphSurface6HChart
open Frontier.RudolphSurface6IArc Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphCaps5Select
open Frontier.RudolphSurface6KPath Frontier.RudolphSurface6JActual
  Frontier.RudolphSurface6DTable Frontier.RudolphSurface6GFrame
  Frontier.RudolphSurface6FMark Frontier.RudolphHandles5Order Frontier.RudolphSeamPaths
  Frontier.RudolphHandle4Tests
variable {X : Type} [TopologicalSpace X] {n m N : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {J : Slice Z A h ≃ₜ ↥(page D.phase)} {B : Forest N} {i : Fin N}



open Path.Homotopic.Quotient

theorem baseChange {Y : Type} [TopologicalSpace Y] {y z : Y}
    (p : Path y y) (d : Path y z) (w : Path z z) :
    cls (((p.trans d).trans w).trans (p.trans d).symm) =
      cls p + cls ((d.trans w).trans d.symm) - cls p := by
  rw [Path.trans_symm]
  change _ = cls ((p.trans ((d.trans w).trans d.symm)).trans p.symm)
  apply congrArg (fun r => Additive.ofMul (MulOpposite.op (FundamentalGroup.fromPath r)))
  simp only [mk_trans,trans_assoc]

theorem trace {C : Cut B i R} {c : Fin (B.copies i)}
    (hp : 0 < B.p i) (hq : 0 < B.q i)
    (hC : Route J C inner c) {y : Slice Z A h} (a : ∀ z, Path y z) :
    ∃ f, Circuit J C c f ∧
      ∀ g : Travel y, ∃ b : Path y (seam C inner c 1),
        -cls (RudolphBookLoops.based C inner c b) =
          g - orient (B.positive (B.root i)) (route a f (B.p i * B.q i)) - g := by
  obtain ⟨v,H,hv,st,_,ar⟩ := hC
  let p := B.p i
  let q := B.q i
  let s := B.positive (B.root i)
  let b := (v + 1/2) / ((p:ℝ)*q)
  have lo : Continuous (longitude s) := by
    cases s
    · exact continuous_inv
    · exact continuous_id
  let f : C(ℝ,Slice Z A h) :=
    ⟨fun t => H (longitude s (cis (b + t / (↑(p*q:ℕ):ℝ))),1),by fun_prop⟩
  refine ⟨f,⟨v,hv,?_⟩,?_⟩
  · intro j t
    obtain ⟨w,hw,e⟩ := ar j t
    refine ⟨w,hw,?_⟩
    have eq : step f j t = H (longitude s (slot p q v j t),1) := by
      change H (longitude s (cis (b + ((j:ℝ)+t*(j+1-(j:ℝ)))/(↑(p*q:ℕ):ℝ))),1) = _
      rw [slot,Nat.cast_mul]
      have h : b + ((j:ℝ)+t*(j+1-(j:ℝ)))/(p*q:ℝ) =
          (v + j + 1/2 + t)/((p:ℝ)*q) := by
        unfold b
        ring
      rw [h]
    rw [eq]
    exact e
  intro g
  obtain ⟨d,e⟩ := rotate a (seam C inner c) H st s b (Nat.mul_pos hp hq) f (fun _ => rfl)
  obtain ⟨z,rfl⟩ := RudolphHandleCups.representative g
  refine ⟨z.trans d,?_⟩
  rw [RudolphBookLoops.based,baseChange,e]
  simp [sub_eq_add_neg,add_assoc,s]

theorem graph : Graph_Stmt := by
  intro X _ n m K idx pos A D Z h x G R J V stable y a
  have num := G.label.numeric G.D.block
  have hp (i) := lt_of_lt_of_le (by decide : 0 < 2) (num.size i).1
  choose f hf using fun i c =>
    trace (hp i) ((hp i).trans (num.size i).2) (actual stable i inner c) a
  refine ⟨f,fun i c => (hf i c).1,?_⟩
  intro g
  choose b hb using fun i c => (hf i c).2 (g i c)
  exact ⟨b,hb⟩

theorem drawing : Drawing_Stmt := by
  intro X _ A D Z h x R J N B V sites U y a f read g L good inter edges cap
  obtain ⟨b,hb⟩ := read.2 g
  refine ⟨y,fun _ => inner,b,L,good,inter,?_⟩
  have eq : (fun i c => -cls (RudolphBookLoops.based (V i) inner c (b i c))) =
      outline B a f g := funext fun i => funext (hb i)
  exact eq.symm ▸ (show Edges B L (outline B a f g) ∧ Cap B (outline B a f g)
    from ⟨edges,cap⟩)

end Frontier.RudolphSurface6LGraph
end

