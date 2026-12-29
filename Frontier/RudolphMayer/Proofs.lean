module

public import Frontier.RudolphMayer.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphMayer
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphSmall FreeAddCommGroup Set
noncomputable section
open scoped Classical
variable {X : Type} [TopologicalSpace X] {D : Type} [TopologicalSpace D]

def cut (U : Set X) : FreeAddCommGroup C(D,X) →+ FreeAddCommGroup C(D,U) :=
  lift fun e => if h : ∀ x, e x ∈ U then
    of (⟨fun x => ⟨e x,h x⟩,by fun_prop⟩ : C(D,U)) else 0

def into (U : Set X) : FreeAddCommGroup C(D,U) →+ FreeAddCommGroup C(D,X) :=
  FreeAddCommGroup.map (fun w => (incl U).comp w)

theorem cut_into (U : Set X) (x : FreeAddCommGroup C(D,U)) : cut U (into U x) = x := by
  suffices h : (cut (D := D) U).comp (into U) = AddMonoidHom.id _ from DFunLike.congr_fun h x
  apply lift_ext
  intro e
  change cut U (of ((incl U).comp e)) = of e
  rw [cut,lift_apply_of,dite_eq_left (show ∀ t, (incl U).comp e t ∈ U from fun t => (e t).property)]
  rfl

theorem overlap (U V : Set X) (x : FreeAddCommGroup C(D,U)) (y : FreeAddCommGroup C(D,V))
    (h : into U x = into V y) :
    ∃ w, FreeAddCommGroup.map (fun z : C(D,↥(U ∩ V)) => (left U V).comp z) w = x := by
  let L := FreeAddCommGroup.map (fun z : C(D,↥(U ∩ V)) => (left U V).comp z)
  have eq : L.comp ((cut (U ∩ V)).comp (into V)) = (cut U).comp (into V) := by
    apply lift_ext
    intro e
    change L (cut (U ∩ V) (of ((incl V).comp e))) = cut U (of ((incl V).comp e))
    simp only [cut,lift_apply_of]
    by_cases he : ∀ t, ((incl V).comp e) t ∈ U
    · rw [dite_eq_left (show ∀ t, ((incl V).comp e) t ∈ U ∩ V from fun t => ⟨he t,(e t).property⟩),
        dite_eq_left he]
      rfl
    · rw [dite_eq_right (show ¬∀ t, ((incl V).comp e) t ∈ U ∩ V from fun k => he fun t => (k t).1),
        dite_eq_right he,map_zero]
  refine ⟨cut (U ∩ V) (into V y),?_⟩
  exact (DFunLike.congr_fun eq y).trans (by rw [AddMonoidHom.comp_apply,← h,cut_into])

theorem push_inj {A B : Type} (f : A → B) (h : Function.Injective f) :
    Function.Injective (FreeAddCommGroup.map f) := by
  let r : C₀ B →+ C₀ A := lift fun x => if h : ∃ a, f a = x then of h.choose else 0
  have eq : r.comp (FreeAddCommGroup.map f) = AddMonoidHom.id _ := by
    apply lift_ext
    intro x
    change r (of (f x)) = of x
    have hx : ∃ a, f a = f x := ⟨x,rfl⟩
    simp only [r,lift_apply_of,dite_eq_left hx,h hx.choose_spec]
  exact Function.LeftInverse.injective (g := r) (fun x => DFunLike.congr_fun eq x)

theorem l0 (U V : Set X) : Function.Injective (push₀ (left U V)) :=
  push_inj (left U V) (fun _ _ h => Subtype.ext (congrArg (fun u : U => u.val) h))

theorem l1 (U V : Set X) : Function.Injective (push₁ (left U V)) :=
  push_inj (fun e : Edge ↥(U ∩ V) => (left U V).comp e) fun _ _ h => ContinuousMap.ext fun t =>
    Subtype.ext (congrArg (fun u : U => u.val) (DFunLike.congr_fun h t))

theorem share (U V : Set X) (c : C₁ ↥(U ∩ V)) :
    push₁ (incl U) (push₁ (left U V) c) = push₁ (incl V) (push₁ (right U V) c) := by
  suffices h : (push₁ (incl U)).comp (push₁ (left U V)) =
      (push₁ (incl V)).comp (push₁ (right U V)) from DFunLike.congr_fun h c
  apply lift_ext
  intro e
  rfl

section
variable {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (h : U ∪ V = univ)
  (a₁ : ∀ c : C₁ X, boundary1 c = 0 → ∃ y, boundary2 y = c)
  (a₂ : ∀ c : C₂ X, boundary2 c = 0 → ∃ y, boundary3 y = c)

include hU hV h a₁ in
theorem reduce₁ (c : C₁ U) (hc : boundary1 c = 0) :
    ∃ (a : C₂ U) (w : C₁ ↥(U ∩ V)), boundary1 w = 0 ∧
      push₁ (left U V) w = c - boundary2 a := by
  obtain ⟨z,hz⟩ := a₁ (push₁ (incl U) c) (by rw [natural₁,hc,map_zero])
  have sm : boundary2 z ∈ small U V unitInterval := by
    rw [hz]
    exact AddSubgroup.mem_sup.mpr ⟨_,⟨c,rfl⟩,0,AddSubgroup.zero_mem _,add_zero _⟩
  obtain ⟨y,hy,he⟩ := (RudolphSmall.split U V hU hV h).1 z sm
  obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩ := AddSubgroup.mem_sup.mp hy
  change boundary2 (push₂ (incl U) a + push₂ (incl V) b) = boundary2 z at he
  rw [map_add,natural₂,natural₂,hz] at he
  obtain ⟨w,hw⟩ := overlap U V (c - boundary2 a) (boundary2 b)
    (show push₁ (incl U) (c - boundary2 a) = push₁ (incl V) (boundary2 b) from
      by rw [map_sub,← he,add_sub_cancel_left])
  change push₁ (left U V) w = _ at hw
  refine ⟨a,w,l0 U V ?_,hw⟩
  rw [← natural₁,hw,map_sub,hc,zero₁,sub_zero,map_zero]

include hU hV h a₂ in
theorem reduce₂ (c : C₂ U) (d : C₂ V)
    (hc : boundary2 (push₂ (incl U) c + push₂ (incl V) d) = 0) :
    ∃ (a : C₃ U) (w : C₂ ↥(U ∩ V)), push₂ (left U V) w = c - boundary3 a := by
  obtain ⟨z,hz⟩ := a₂ _ hc
  have sm : boundary3 z ∈ small U V Δ2 := by
    rw [hz]
    exact AddSubgroup.mem_sup.mpr ⟨_,⟨c,rfl⟩,_,⟨d,rfl⟩,rfl⟩
  obtain ⟨y,hy,he⟩ := (RudolphSmall.split U V hU hV h).2 z sm
  obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩ := AddSubgroup.mem_sup.mp hy
  change boundary3 (push₃ (incl U) a + push₃ (incl V) b) = boundary3 z at he
  rw [map_add,natural₃,natural₃,hz] at he
  refine ⟨a,overlap U V (c - boundary3 a) (boundary3 b - d) ?_⟩
  change push₂ (incl U) (c - boundary3 a) = push₂ (incl V) (boundary3 b - d)
  rw [map_sub,map_sub]
  exact sub_eq_sub_iff_add_eq_add.mpr (by rw [← he,add_comm])

end

theorem mayer : Mayer_Stmt := by
  intro A _ U V hU hV h a₁ a₂ b t ht hv
  obtain ⟨v,hv⟩ := hv
  let T := of t.toContinuousMap
  have unique (m : ℤ) (y : C₂ U) (hy : boundary2 y = m • push₁ (left U V) T) : m = 0 := by
    have closed : boundary2 (push₂ (incl U) y + push₂ (incl V) (-(m • v))) = 0 := by
      rw [map_add,natural₂,natural₂,hy,map_neg,map_zsmul,map_zsmul,hv,map_neg,map_zsmul,
        share]
      exact add_neg_cancel _
    obtain ⟨a,w,hw⟩ := reduce₂ hU hV h a₂ _ _ closed
    have e : boundary2 w = m • T := by
      apply l1 U V
      rw [← natural₂,hw,map_sub,hy,zero₂,sub_zero,map_zsmul]
    have q := ht.one 0 (map_zero _)
    exact q.unique ⟨-w,by rw [map_neg,e,zero_sub]⟩ ⟨0,by simp⟩
  constructor
  · intro c hc
    obtain ⟨a,w,hw,he⟩ := reduce₁ hU hV h a₁ c hc
    obtain ⟨m,y,hy⟩ := (ht.one w hw).exists
    have eq : boundary2 (a + push₂ (left U V) y) = c - m • push₁ (left U V) T := by
      rw [map_add,natural₂,hy,map_sub,he,map_zsmul]
      unfold T
      abel
    refine ⟨m,⟨_,eq⟩,?_⟩
    rintro n ⟨z,hz⟩
    change boundary2 z = c - n • push₁ (left U V) T at hz
    exact sub_eq_zero.mp (unique (n-m) (a + push₂ (left U V) y - z)
      (by rw [map_sub,eq,hz,sub_smul]; abel))
  · intro c hc
    obtain ⟨a,w,hw⟩ := reduce₂ hU hV h a₂ c 0 (by rw [map_zero,add_zero,natural₂,hc,map_zero])
    have closed : boundary2 w = 0 := by
      apply l1 U V
      rw [← natural₂,hw,map_sub,hc,zero₂,sub_zero,map_zero]
    obtain ⟨z,hz⟩ := ht.two w closed
    exact ⟨push₃ (left U V) z + a,by rw [map_add,natural₃,hz,hw,sub_add_cancel]⟩

theorem tube : Tube_Stmt := by
  rintro A _ U V hU hV h a ⟨H⟩ b ⟨K⟩ i r d e
  apply mayer U V hU hV h (contract₁ a H) (contract₂ a H)
    (turn.map i.continuous) (transfer i r d e _ (fun _ => rfl))
  apply contract₁ b K
  rw [natural₁,boundary1,lift_apply_of]
  change push₀ _ (of ((turn.map i.continuous) 1) - of ((turn.map i.continuous) 0)) = 0
  rw [Path.source,Path.target,sub_self,map_zero]

end
end Frontier.RudolphMayer
