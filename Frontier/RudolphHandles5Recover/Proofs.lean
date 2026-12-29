module

public import Frontier.RudolphHandles5Recover.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphPageH1 Frontier.RudolphSingular Frontier.RudolphHandlePeriods
  Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphMonodromy
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphBookGlue
  Frontier.RudolphBookScale Frontier.RudolphBookActual Frontier.RudolphSeamPaths
  Frontier.RudolphHandle4Grid Frontier.RudolphHandle4Bridge
  Frontier.RudolphHandle4Cycles Frontier.RudolphHandle4Tests
  Frontier.RudolphHandle4Radial Frontier.RudolphHandle4Rim
  Frontier.RudolphCircle FreeAddCommGroup
open Set Filter Topology
open scoped unitInterval Classical

namespace Frontier.RudolphHandles5Recover

open Frontier.RudolphHandles5Rank Frontier.RudolphHandles5Detect
variable {Y : Type} [TopologicalSpace Y] {N S : ℕ} {D : Forest N} {f : C(Y,Y)}
  {k : Type} [Field k] {P : Handles D Y} {B : Family D f}

open Frontier.RudolphHandles5Turn Frontier.RudolphHandles5Branch Frontier.RudolphHandles5Probe

open Frontier.RudolphHandles5Region Frontier.RudolphLocal5

set_option maxHeartbeats 1900000 in
theorem recover : Recover_Stmt := by
  intro Y _ N D f P B k _ inj bound dual
  let r : closed k Y →ₗ[k] (Crop D → k) := {
    toFun := fun z x => lift z.val (picked B x)
    map_add' := by
      intro z w
      funext x
      change readCell _ (z+w) _ = readCell _ z _ + readCell _ w _
      simp only [RudolphHandle4Cycles.read,Submodule.coe_add,Pi.add_apply]
      abel
    map_smul' := by
      intro a z
      funext x
      change readCell _ (a • z) _ = a • readCell _ z _
      simp only [RudolphHandle4Cycles.read,Submodule.coe_smul,Pi.smul_apply,smul_sub] }

  have ex : exacts k Y ≤ r.ker := by
    rintro z ⟨v,hv⟩
    have he : lift z.val = (lift v).comp boundary1 := by
      ext e
      simp only [AddMonoidHom.comp_apply,boundary1,lift_apply_of,map_sub,hv]
    rw [LinearMap.mem_ker]
    funext x
    change lift z.val (picked B x) = 0
    rw [he,AddMonoidHom.comp_apply,picked,(RudolphHandle4Cycles.cycles _).2,map_zero]
  let Q := (exacts k Y).liftQ r ex
  unfold Dual at dual
  choose a ha loc using dual
  let A (v : Crop D → k) : H1 k Y := ∑ x, v x • Submodule.Quotient.mk (a x)
  have qa (x y : Crop D) :
      Q (Submodule.Quotient.mk (a x)) y = if y = x then 1 else 0 := ha x y
  have rt (v : Crop D → k) : Q (A v) = v := by
    unfold A
    rw [map_sum]
    funext y
    simp only [map_smul,Finset.sum_apply,Pi.smul_apply,qa,smul_eq_mul,mul_ite,mul_zero,
      mul_one,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have sur : Function.Surjective Q := fun v => ⟨A v,rt v⟩
  let _ := FiniteDimensional.of_injective _ inj
  have upper := LinearMap.finrank_le_finrank_of_injective inj
  have lower := LinearMap.finrank_le_finrank_of_surjective sur
  have size : Module.finrank k (Fin P.g × Bool → k) ≤ Module.finrank k (Crop D → k) := by
    rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,mul_comm]
    exact bound
  have iq := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm (upper.trans size) lower) (f := Q)).mpr sur
  have sp := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm upper (size.trans lower)) (f := P.rows k)).mp inj
  refine ⟨⟨inj,sp⟩,?_,?_⟩
  · intro z i hz y
    let u : H1 k Y := Submodule.Quotient.mk z
    let v (x : Crop D) := if x.1 = i then Q u x else 0
    have same : A (Q u) = u := iq (rt (Q u))
    have eq (t : Fin P.g × Bool) (x : Crop D) (h : P.node t.1 ≠ x.1) :
        P.rows k (Submodule.Quotient.mk (a x)) t = 0 := loc x t h
    have zero : A v = 0 := by
      apply inj
      rw [map_zero]
      funext t
      by_cases h : P.node t.1 = i
      · have row : P.rows k u t = 0 := hz t h
        change _ = (0:k)
        rw [← row]
        conv_rhs => rw [← same]
        unfold A
        simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply]
        apply Finset.sum_congr rfl
        intro x _
        by_cases m : x.1 = i
        · simp only [v,m,ite_true]
        rw [eq t x (fun e => m (e.symm.trans h)),smul_zero,smul_zero]
      unfold A
      simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply]
      apply Finset.sum_eq_zero
      intro x _
      by_cases m : x.1 = i
      · rw [eq t x (fun e => h (e.trans m)),smul_zero]
      simp only [v,ite_eq_right m,zero_smul]
    have ev := congrFun (rt v).symm (⟨i,y⟩ : Crop D)
    rw [zero,map_zero,Pi.zero_apply] at ev
    simp only [v,ite_true] at ev
    exact ev
  intro v
  obtain ⟨z,ez⟩ := Submodule.Quotient.mk_surjective _ (A v)
  exact ⟨z,congrFun ((congrArg Q ez).trans (rt v))⟩

theorem board_caps (num : Numeric D S) (caps : ∀ i, ∃ w, boundary2 w = RudolphHandle4Cycles.strip (B i)) (z : closed k Y) (l : Fin N)
    (g : ℕ → ℕ → ℕ → k) (hg : Balanced (D.copies l) (D.p l) (D.q l) g)
    (he : ∀ x : Box (D.copies l) (D.p l - 1) (D.q l - 1),
      lift z.val (picked B ⟨l,x⟩) = g x.1 x.2.1 x.2.2)
    (j : ℕ) (hj : j < period D l) :
    ∃ x : Box (D.copies l) (D.p l) (D.q l), (index _ _ _ x).val = j ∧
      readCell (B l) z j = g x.1 x.2.1 x.2.2 := by
  obtain ⟨x,hx⟩ := (bij (num.coprime l)).2 (⟨j,hj⟩ : Fin (D.copies l*(D.p l*D.q l)))
  have eq := congrArg Fin.val hx
  obtain ⟨hb,inside⟩ := balance (B l) z (caps l)
  refine ⟨x,eq,?_⟩
  change (index _ _ _ x).val = j at eq
  rw [← eq,inside]
  exact (RudolphHandle4Grid.complete (num.size l).1 (num.size l).2).2 _ g hb hg he x


set_option maxHeartbeats 1200000 in
theorem test : RudolphHandles5Recover.Test_Stmt := by
  intro Y _ _ _ _ N S D f B M num placed caps
  obtain ⟨L,pl,s⟩ := region num placed
  refine ⟨L,pl,s,?_⟩
  intro P rel bound away k _ sk sees
  have nz : S ≠ 0 := fun e => sk (by rw [e,Nat.cast_zero])
  have inj := RudolphHandles5Detect.detect M rel sees
  obtain ⟨_,low,onto⟩ := recover inj bound (dual num sk s away)
  choose a ha using fun i =>
    loop (B i) (PathConnectedSpace.joined P.home ((B i).edge 0)).somePath
  choose l hl using ha
  refine ⟨⟨bound.trans_eq (RudolphHandle4Grid.size num nz),?_,l,?_,?_,?_⟩,
    fun z i j => ((hl i).2.2 z j).1⟩
  · intro z h
    apply (Submodule.Quotient.mk_eq_zero _).mp
    apply inj
    rw [map_zero]
    exact funext h
  · intro i z
    have eq := ((hl i).2.2 z 0).2
    rw [zero_add] at eq
    rw [((hl i).2.2 z _).1,period,eq,← ((hl i).2.2 z 0).1]
    rfl
  · intro i z h j hj
    rw [((hl i).2.2 z j).1]
    obtain ⟨_,_,e⟩ := board_caps num caps z i (fun _ _ _ => 0) (by simp [RudolphHandle4Grid.Balanced]) (low z i h) j hj
    exact e
  intro i
  let v := fun x : Crop D => if i = x.1 then tile k x.2.1 x.2.2.1 x.2.2.2 else 0
  obtain ⟨z,hz⟩ := onto v
  refine ⟨z,?_⟩
  intro m j hj
  rw [((hl m).2.2 z j).1]
  by_cases eq : i = m
  · subst m
    obtain ⟨x,hx,ex⟩ := board_caps num caps z i (tile k)
      (RudolphHandle4Grid.complete (num.size i).1 (num.size i).2).1
      (fun x => by rw [hz];simp [v]) j hj
    rw [ite_eq_left rfl,ex,← hx]
    exact ((RudolphHandle4Grid.identify (num.coprime i)).2 (num.level i) (num.size i).1
      (num.size i).2 k x).symm
  rw [ite_eq_right eq]
  obtain ⟨_,_,e⟩ := board_caps num caps z m (fun _ _ _ => 0) (by simp [RudolphHandle4Grid.Balanced])
    (fun x => by rw [hz];simp [v,eq]) j hj
  exact e


end Frontier.RudolphHandles5Recover
end
