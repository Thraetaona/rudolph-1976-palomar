module

public import Frontier.RudolphSchreier.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphSchreier
noncomputable section

variable {P G : Type} [AddGroup P] [AddGroup G]

/-- Every left coset has a representative of degree zero, without
normality of the cyclic subgroup. -/
theorem index (l : G →+ ℤ) [Finite l.ker] {u : G} (h : l u = 1) :
    (AddSubgroup.zmultiples u).FiniteIndex := by
  let H := AddSubgroup.zmultiples u
  let f : l.ker → G ⧸ H := fun x => QuotientAddGroup.mk x.val
  have q : Function.Surjective f := by
    intro c
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective c
    have zero : x - l x • u ∈ l.ker := by
      rw [AddMonoidHom.mem_ker,map_sub,map_zsmul,h,zsmul_one,Int.cast_id,sub_self]
    refine ⟨⟨_,zero⟩,QuotientAddGroup.eq.mpr ?_⟩
    change -(x - l x • u) + x ∈ AddSubgroup.zmultiples u
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨l x,?_⟩
    rw [sub_eq_add_neg,neg_add_rev,neg_neg,add_assoc,neg_add_cancel,add_zero]
  let _ : Finite (G ⧸ H) := Finite.of_surjective f q
  exact AddSubgroup.finiteIndex_of_finite_quotient

private abbrev pre (π : P →+ G) (t : P) := (AddSubgroup.zmultiples (π t)).comap π

private lemma cyclic {π : P →+ G} {l : G →+ ℤ} {t : P} (h : l (π t) = 1)
    (x : pre π t) : π x.val = l (π x.val) • π t := by
  obtain ⟨z,e⟩ := AddSubgroup.mem_zmultiples_iff.mp (AddSubgroup.mem_comap.mp x.property)
  rw [← e,map_zsmul,h,zsmul_one,Int.cast_id]

private def strip {π : P →+ G} {l : G →+ ℤ} {t : P} (h : l (π t) = 1)
    (x : pre π t) : π.ker :=
  ⟨x.val - l (π x.val) • t,by
    rw [AddMonoidHom.mem_ker,map_sub,map_zsmul,sub_eq_zero]
    exact cyclic h x⟩

private def read {π : P →+ G} {l : G →+ ℤ} {t : P} (h : l (π t) = 1)
    (z : ℤ) (x : pre π t) : π.ker :=
  ⟨z • t + (strip h x).val - z • t,by
    rw [AddMonoidHom.mem_ker,map_sub,map_add,show π (strip h x).val = 0 from
      (strip h x).property,add_zero,sub_self]⟩

private lemma read_zero {π : P →+ G} {l : G →+ ℤ} {t : P} (h : l (π t) = 1) (z : ℤ) :
    read h z 0 = 0 := by
  apply Subtype.ext
  change z • t + (0 - l (π 0) • t) - z • t = 0
  simp

private lemma read_add {π : P →+ G} {l : G →+ ℤ} {t : P} (h : l (π t) = 1)
    (z : ℤ) (x y : pre π t) :
    read h z (x+y) = read h z x + read h (z+l (π x.val)) y := by
  apply Subtype.ext
  change z • t + (x.val + y.val - l (π (x.val+y.val)) • t) - z • t =
    (z • t + (x.val - l (π x.val) • t) - z • t) +
      ((z+l (π x.val)) • t + (y.val - l (π y.val) • t) - (z+l (π x.val)) • t)
  rw [map_add,map_add,add_zsmul,add_zsmul]
  simp only [sub_eq_add_neg,neg_add_rev,add_assoc,neg_add_cancel_left]

/-- The infinite cyclic direction still supplies all translates after
passing to any finite-by-cyclic refinement. -/
theorem generate : Generate_Stmt := by
  intro P G _ _ _ π l _ t h
  let _ := index l h
  let _ : AddGroup.FG (pre π t) := AddSubgroup.fg_of_index_ne_zero _
  obtain ⟨S,gen,fin⟩ := AddGroup.fg_iff.mp (inferInstance : AddGroup.FG (pre π t))
  let B := strip h '' S
  let H := AddSubgroup.closure
    {x : π.ker | ∃ s ∈ B, ∃ z : ℤ, x.val = z • t + s.val - z • t}
  have all (g : pre π t) : ∀ z, read h z g ∈ H := by
    have hg : g ∈ AddSubgroup.closure S := by rw [gen]; trivial
    induction hg using AddSubgroup.closure_induction with
    | mem x hx =>
      intro z
      exact AddSubgroup.subset_closure ⟨strip h x,Set.mem_image_of_mem _ hx,z,rfl⟩
    | zero =>
      intro z
      rw [read_zero]
      exact H.zero_mem
    | add x y _ _ ix iy =>
      intro z
      rw [read_add]
      exact H.add_mem (ix _) (iy _)
    | neg x _ ix =>
      intro z
      have eq := read_add h (z - l (π x.val)) x (-x)
      rw [sub_add_cancel,add_neg_cancel,read_zero] at eq
      rw [← neg_eq_of_add_eq_zero_right eq.symm]
      exact H.neg_mem (ix _)
  refine ⟨B,fin.image _,top_le_iff.mp ?_⟩
  intro g _
  have gx : g.val ∈ pre π t := by
    rw [AddSubgroup.mem_comap,show π g.val = 0 from g.property]
    exact AddSubgroup.zero_mem _
  have e : read h 0 ⟨_,gx⟩ = g := by
    apply Subtype.ext
    change (0:ℤ) • t + (g.val - l (π g.val) • t) - (0:ℤ) • t = g.val
    rw [show π g.val = 0 from g.property,map_zero,zero_zsmul,sub_zero,zero_add,sub_zero]
  exact e ▸ all ⟨_,gx⟩ 0

end
end Frontier.RudolphSchreier
