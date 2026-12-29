module

public import Frontier.RudolphXChains.Statements
public import Frontier.RudolphLift.Proofs
public import Mathlib.Tactic.Abel

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphXChains
open FreeAddCommGroup Frontier.RudolphLift

theorem exterior : Exterior_Stmt := by
  intro G I J K _ X deg t h
  constructor
  · refine ⟨h.one,?_⟩
    intro W _ q ht g
    let l := lift fun i => q (X.lab i)
    have closed : l.comp (d2 X) = 0 := by
      apply lift_ext
      intro j
      simp only [l,d2,AddMonoidHom.comp_apply,lift_apply_of,map_sub,map_add,
        AddMonoidHom.zero_apply,← map_add q,h.face,sub_self]
    obtain ⟨y,hy⟩ := h.h1 g
    have e : l (d2 X y) = 0 := DFunLike.congr_fun closed y
    rw [hy,map_sub,map_zsmul] at e
    simpa only [l,lift_apply_of,h.edge,ht,zsmul_zero,sub_zero] using e
  · intro W _ c hc
    let l := lift fun j => c (X.lab (X.a j)) (X.lab (X.b j))
    have closed : l.comp (d3 X) = 0 := by
      apply lift_ext
      intro d
      obtain ⟨e1,e2,e3,e4,e5⟩ := h.tetra d
      simp only [l,d3,AddMonoidHom.comp_apply,lift_apply_of,map_sub,map_add,
        AddMonoidHom.zero_apply,e3,e4,e5,← h.face,e1,e2]
      have a := hc (X.lab (X.a (X.f3 d))) (X.lab (X.b (X.f3 d))) (X.lab (X.b (X.f1 d)))
      rw [show c (X.lab (X.a (X.f3 d))) (X.lab (X.b (X.f3 d))) = _ from
        eq_sub_of_add_eq a]
      abel
    choose y hy using h.h1
    refine ⟨fun g => -l (y g),?_⟩
    intro g k
    obtain ⟨j,ea,eb,ec⟩ := h.disk g k
    have cycle : d2 X (y g + y k - y (g+k) - of j) = 0 := by
      rw [map_sub,map_sub,map_add,hy,hy,hy,map_add,add_zsmul,d2,lift_apply_of,ea,eb,ec]
      abel
    obtain ⟨z,hz⟩ := h.h2 _ cycle
    have e : l (d3 X z) = 0 := DFunLike.congr_fun closed z
    rw [hz,map_sub,map_sub,map_add] at e
    have value : l (of j) = c g k := by simp only [l,lift_apply_of,ea,eb,h.edge]
    rw [value] at e
    change -l (y (g+k)) = -l (y g) + -l (y k) + c g k
    rw [← sub_eq_zero.mp e, ← neg_add, ← add_sub_assoc, neg_add_cancel, zero_sub]

theorem central : Central_Stmt := by
  intro G I J K A V _ _ _ X deg t R U δ n a B h f u
  obtain ⟨m,z⟩ := exterior X deg t h
  exact equivariant_lift deg t R U δ n a B m z f u

end Frontier.RudolphXChains
