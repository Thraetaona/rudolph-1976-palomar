module

public import Frontier.RudolphCohom6Extend.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphSmall Frontier.RudolphModel5 Frontier.RudolphCaps5Glue
  FreeAddCommGroup Set Topology
open scoped unitInterval
namespace Frontier.RudolphCohom6Extend

variable {X S B : Type} [TopologicalSpace X] [TopologicalSpace S]


theorem annihilates {U V : Set X} (z : Edge X → ℝ) (hu : Local U z) (hv : Local V z)
    {c : C₂ X} (hc : c ∈ small U V Δ2) : lift z (boundary2 c) = 0 := by
  have aux (A : Set X) (h : Local A z) :
      ((lift z).comp boundary2).comp (push₂ (inc A)) = 0 := by
    apply lift_ext
    intro a
    change lift z (boundary2 (of ((inc A).comp a))) = 0
    rw [boundary2,lift_apply_of,map_sub,map_add,lift_apply_of,lift_apply_of,lift_apply_of]
    exact sub_eq_zero.mpr (h a)
  obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩ := AddSubgroup.mem_sup.mp hc
  rw [map_add,map_add]
  exact (congrArg₂ (· + ·) (DFunLike.congr_fun (aux U hu) a)
    (DFunLike.congr_fun (aux V hv) b)).trans (zero_add _)

theorem approximate {U V : Set X} (ou : IsOpen U) (ov : IsOpen V) (cov : U ∪ V = univ)
    (e : Edge X) : ∃ t : C₂ X, of e + boundary2 t ∈ small U V I := by
  have shr : Shrinks (X := X) d₁ := by
    intro f R h
    change d₁ (of f) ∈ R
    rw [d₁,lift_apply_of]
    exact R.add_mem (h L halfLo) (h H halfHi)
  obtain ⟨n,hn⟩ := (tiny _ _ ou ov cov (0 : I) bd d₁ shr (of e)).exists
  let D : AddMonoid.End (C₁ X) := d₁
  have aux (m : ℕ) : ∃ t : C₂ X, of e + boundary2 t = (D^m) (of e) := by
    induction m with
    | zero => exact ⟨0,by rw [map_zero,add_zero]; rfl⟩
    | succ j ih =>
      obtain ⟨t,ht⟩ := ih
      refine ⟨t + h₁ (of e + boundary2 t),?_⟩
      rw [pow_succ',map_add,hom₁,← add_assoc,add_sub_cancel,ht]
      rfl
  obtain ⟨t,ht⟩ := aux n
  exact ⟨t,ht.symm ▸ hn⟩

theorem extend : Extend_Stmt := by
  intro X _ U V ou ov cov z hu hv
  choose t ht using approximate ou ov cov
  let r (e : Edge X) := of e + boundary2 (t e)
  have van (a : C₂ X) (ha : boundary2 a ∈ small U V I) : lift z (boundary2 a) = 0 := by
    obtain ⟨y,hy,eq⟩ := (RudolphSmall.split U V ou ov cov).1 a ha
    rw [← eq]
    exact annihilates z hu hv hy
  let w : closed ℝ X := ⟨fun e => lift z (r e),by
    intro a
    apply sub_eq_zero.mp
    rw [← map_add,← map_sub]
    let b := of a + (t (e01 a) + t (e12 a) - t (e02 a))
    have eq : r (e01 a) + r (e12 a) - r (e02 a) = boundary2 b := by
      unfold r b
      rw [map_add,map_sub,map_add]
      conv_rhs => lhs; rw [boundary2,lift_apply_of]
      abel
    rw [eq]
    apply van
    rw [← eq]
    exact (small _ _ _).sub_mem ((small _ _ _).add_mem (ht _) (ht _)) (ht _)⟩
  have restrict (e : Edge X) (he : of e ∈ small U V I) : w.val e = z e := by
    change lift z (of e + boundary2 (t e)) = z e
    have mem := (small _ _ _).sub_mem (ht e) he
    rw [add_sub_cancel_left] at mem
    rw [map_add,lift_apply_of,van _ mem,add_zero]
  refine ⟨w,⟨fun e => restrict _ ((le_sup_left : _ ≤ small U V I) ⟨of e,rfl⟩),
      fun e => restrict _ ((le_sup_right : _ ≤ small U V I) ⟨of e,rfl⟩)⟩,?_⟩
  intro a ha
  have eq (c : C₁ X) (hc : c ∈ small U V I) : lift a.val c = lift z c := by
    have agree (A : Set X) (h : ∀ e : Edge ↥A, a.val ((inc A).comp e) = z ((inc A).comp e)) :
        (lift a.val).comp (push₁ (inc A)) = (lift z).comp (push₁ (inc A)) := by
      apply lift_ext
      intro e
      change lift a.val (of ((inc A).comp e)) = lift z (of ((inc A).comp e))
      rw [lift_apply_of,lift_apply_of,h]
    obtain ⟨_,⟨b,rfl⟩,_,⟨d,rfl⟩,rfl⟩ := AddSubgroup.mem_sup.mp hc
    rw [map_add,map_add]
    exact congrArg₂ (· + ·) (DFunLike.congr_fun (agree _ ha.1) b)
      (DFunLike.congr_fun (agree _ ha.2) d)
  have ann : (lift a.val).comp boundary2 = 0 := by
    apply lift_ext
    intro f
    change lift a.val (boundary2 (of f)) = 0
    rw [boundary2,lift_apply_of,map_sub,map_add,lift_apply_of,lift_apply_of,lift_apply_of]
    exact sub_eq_zero.mpr (a.property f)
  apply Subtype.ext
  funext e
  change a.val e = lift z (r e)
  rw [← eq _ (ht e)]
  rw [map_add,lift_apply_of,show lift a.val (boundary2 (t e)) = 0 from DFunLike.congr_fun ann _,add_zero]

theorem local_exact : Local_Stmt := by
  intro X _ U V ou ov cov z g hu hv
  let w : closed ℝ X := ⟨fun e => g (e 1) - g (e 0),by
    intro a
    change g (e01 a 1) - g (e01 a 0) + (g (e02 a 1) - g (e01 a 1)) = g (e02 a 1) - g (e01 a 0)
    abel⟩
  have ex := extend ou ov cov w.val (fun f => w.property ((inc U).comp f))
    (fun f => w.property ((inc V).comp f))
  have eq : z = w := ex.unique (show (∀ e : Edge ↥U, z.val ((inc U).comp e) = w.val ((inc U).comp e)) ∧
      (∀ e : Edge ↥V, z.val ((inc V).comp e) = w.val ((inc V).comp e)) from ⟨hu,hv⟩)
    ⟨fun _ => rfl,fun _ => rfl⟩
  rw [eq]
  intro e
  rfl

end Frontier.RudolphCohom6Extend
end
