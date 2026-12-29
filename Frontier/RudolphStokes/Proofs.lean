module

public import Frontier.RudolphStokes.Statements
public import Frontier.RudolphPageCups.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphStokes
open Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphSingular
  Frontier.RudolphPageH1 Frontier.RudolphPageCups Frontier.RudolphCircle
  Frontier.RudolphStep FreeAddCommGroup
open scoped unitInterval
noncomputable section

variable {k : Type} [Field k] {X Y B : Type}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]


theorem boundary_boundary (D : C₄ X) : boundary3 (boundary4 D) = 0 := by
  suffices e : (boundary3 (X := X)).comp boundary4 = 0 from DFunLike.congr_fun e D
  apply lift_ext
  intro d
  simp only [boundary3,boundary4,AddMonoidHom.comp_apply,lift_apply_of,map_add,map_sub,
    AddMonoidHom.zero_apply]
  rw [show f0 (d1 d) = f0 (d0 d) from rfl,
    show f0 (d2 d) = f1 (d0 d) from rfl,show f0 (d3 d) = f2 (d0 d) from rfl,
    show f0 (d4 d) = f3 (d0 d) from rfl,show f1 (d2 d) = f1 (d1 d) from rfl,
    show f1 (d3 d) = f2 (d1 d) from rfl,show f1 (d4 d) = f3 (d1 d) from rfl,
    show f2 (d3 d) = f2 (d2 d) from rfl,show f2 (d4 d) = f3 (d2 d) from rfl,
    show f3 (d4 d) = f3 (d3 d) from rfl]
  abel

def lineRaw (H : X → ℝ) (g : Edge X → k) (a : Tri X) : k :=
  (step k H (e01 a 1) - step k H (e01 a 0)) * g (e12 a)

theorem coboundary (z : closed k X) (H : X → ℝ) (g : Edge X → k) (D : C₄ X) :
    vol z (secondRaw H g) D = volume z (lineRaw H g) (boundary4 D) := by
  suffices eq : vol z (secondRaw H g) = (volume z (lineRaw H g)).comp boundary4 from
    DFunLike.congr_fun eq D
  apply lift_ext
  intro d
  simp only [vol,secondRaw,boundary4,volume,lineRaw,dg,AddMonoidHom.comp_apply,
    lift_apply_of,map_add,map_sub]
  let a := f3 (d4 d)
  let b := f0 (d0 d)
  let r := step k H (e12 a 0)
  let s := step k H (e12 a 1)
  let t := step k H (e01 b 1)
  change z.val (e01 a) * ((s-r) * (g (e01 b) + g (e12 b) - g (e02 b))) =
    z.val (e12 a) * ((t-s) * g (e12 b)) - z.val (e02 a) * ((t-s) * g (e12 b)) +
    z.val (e01 a) * ((t-r) * g (e12 b)) - z.val (e01 a) * ((s-r) * g (e02 b)) +
    z.val (e01 a) * ((s-r) * g (e01 b))
  rw [← z.property a]
  ring

theorem constantStep (k : Type) [Field k] (v : I → ℝ) (vc : Continuous v)
    (miss : ∀ t, v t ≠ 0) : step k v 1 = step k v 0 := by
  have side (a b : I) (ha : 0 ≤ v a) : 0 ≤ v b := by
    by_contra! hb
    obtain ⟨x,_,hx⟩ := isPreconnected_univ.intermediate_value
      (Set.mem_univ b) (Set.mem_univ a) vc.continuousOn (show (0:ℝ) ∈ Set.Icc (v b) (v a) from
        ⟨hb.le,ha⟩)
    exact miss x hx
  exact if_congr (Iff.intro (side 1 0) (side 0 1)) rfl rfl

theorem zeroAway (z : closed k X) (H : X → ℝ) (hH : Continuous H) (g : Edge X → k) :
    away H ≤ (volume z (lineRaw H g)).ker := by
  apply (AddSubgroup.closure_le _).mpr
  rintro a ⟨d,hd,rfl⟩
  apply AddMonoidHom.mem_ker.mpr
  rw [volume,lift_apply_of,lineRaw]
  have eq : step k H (e01 (f0 d) 1) = step k H (e01 (f0 d) 0) :=
    constantStep k (H ∘ e01 (f0 d)) (hH.comp (e01 (f0 d)).continuous) (fun _ => hd _)
  rw [eq,sub_self,zero_mul,mul_zero]


theorem natural (z : closed k X) (H : X → ℝ) (h : Y → ℝ) (g : Edge X → k)
    (i : C(Y,X)) (hi : ∀ y, H (i y) = h y) (w : closed k Y)
    (gw : ∀ e, g (i.comp e) = w.val e) (b : C₃ Y) :
    volume z (lineRaw H g) (push₃ i b) = volume (pre k i z) (RudolphPageCups.line h w) b := by
  suffices e : (volume z (lineRaw H g)).comp (push₃ i) =
      volume (pre k i z) (RudolphPageCups.line h w) from DFunLike.congr_fun e b
  apply lift_ext
  intro d
  change volume z (lineRaw H g) (of (i.comp d)) = _
  simp only [volume,lift_apply_of,lineRaw,RudolphPageCups.line]
  have e (u : I) : step k H (e01 (f0 (i.comp d)) u) = step k h (e01 (f0 d) u) := by
    change (if 0 ≤ H (i (e01 (f0 d) u)) then (1:k) else 0) = _
    rw [hi]
    rfl
  rw [e,e,show e12 (f0 (i.comp d)) = i.comp (e12 (f0 d)) from rfl,gw]
  rfl

theorem stokes : Stokes_Stmt := by
  intro k X Y B _ _ _ _ A F p h L i H hH hi c _ D fill ω hω z g w gw t
  obtain ⟨a,b,ha,hb,eq⟩ := fill
  have bd := AddMonoidHom.mem_ker.mp (zeroAway z H hH g eq)
  rw [map_sub,sub_eq_zero] at bd
  rw [coboundary,bd,natural z H (fun y => h y.val) g i hi w gw]
  have ev := RudolphPageCups.prism (slab L a b) (fun y => h y.val)
    _ _ (fun x => L.height x a) (fun x => L.height x b) (pre k i z) w c
  rw [ite_eq_right (not_le.mpr ha),ite_eq_left hb,zero_sub,neg_one_mul,← hω] at ev
  refine ev.trans ?_
  change -ω (pull k (slice L a) (pull k i (Submodule.Quotient.mk z)))
    (pull k (slice L b) (Submodule.Quotient.mk w)) = _
  rw [homotopy k (slab L a t),homotopy k (slab L b t),← compose]
  rfl

end
end Frontier.RudolphStokes
