module

public import Frontier.RudolphHandles5Rank.Statements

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

namespace Frontier.RudolphHandles5Rank

open Frontier.RudolphHandles5Branch Frontier.RudolphHandles5Probe
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {p q : ℕ}

/-- The two constant rims permit extension across an arbitrary compact gluing. -/
theorem extend [CompactSpace X] [T2Space Y] (ι : C(X,Y)) (inj : Function.Injective ι)
    (F : C(X,Circle)) (hf : ∀ x, ι x ∉ interior (range ι) → F x = 1) :
    ∃ G : C(Y,Circle), (∀ x, G (ι x) = F x) ∧ ∀ y ∉ range ι, G y = 1 := by
  let g : Y → Circle := Function.extend ι F (fun _ => 1)
  have on (x) : g (ι x) = F x := inj.extend_apply _ _ _
  have off (y) (hy : y ∉ range ι) : g y = 1 := by
    unfold g Function.extend
    exact dite_eq_right hy
  have c : ContinuousOn g (range ι) := by
    let a : X → ↥(range ι) := fun x => ⟨ι x, x, rfl⟩
    have ca : Continuous a := ι.continuous.subtype_mk _
    have onto : Function.Surjective a := by
      rintro ⟨_,x,rfl⟩
      exact ⟨x,rfl⟩
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply (ca.isClosedMap.isQuotientMap ca onto).continuous_iff.mpr
    exact F.continuous.congr (fun x => (on x).symm)
  have d : ContinuousOn g (interior (range ι))ᶜ := by
    apply (continuousOn_const (c := (1:Circle))).congr
    intro y hy
    by_cases m : y ∈ range ι
    · obtain ⟨x,rfl⟩ := m
      exact (on x).trans (hf x hy)
    exact off _ m
  refine ⟨⟨g,?_⟩,on,off⟩
  rw [← continuousOn_univ]
  apply (c.union_of_isClosed d (isCompact_range ι.continuous).isClosed isOpen_interior.isClosed_compl).mono
  intro y _
  by_cases m : y ∈ interior (range ι)
  · exact Or.inl (interior_subset m)
  exact Or.inr m

theorem compact (p q : ℕ) : CompactSpace (layer p q) := by
  have sh : IsCompact (shell p q) :=
    (solid_compact _).inter_right (isClosed_le continuous_const (cont_value p q).norm)
  let _ := isCompact_iff_compactSpace.mp sh
  have nz (x : ↥(shell p q)) : value p q x.val ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) x.property.2)
  have co := direction_cont ((cont_value p q).comp continuous_subtype_val) nz
  exact isCompact_iff_compactSpace.mp ((isClosed_eq co continuous_const).isCompact)

theorem turn_arc (G : C(Y,Circle)) (e : Edge Y) (u : Edge ℝ) (h : ∀ t, G (e t) = cis (u t)) :
    turnRead G (of e) = (u 1 - u 0) * (2 * Real.pi) := by
  let v : Edge ℝ := ⟨fun t => u t * (2 * Real.pi),by fun_prop⟩
  change RudolphMeridianLog.changeArg (of (G.comp e)) = _
  rw [RudolphMeridianLog.delta (G.comp e) v (fun t => (h t).symm),sub_mul]
  rfl

theorem cellDiff {n : ℕ} {f : C(Y,Y)} (U : Bridge f n p q) (a : Fin n)
    (b : Fin (p-1)) (c : Fin (q-1)) :
    cell U (offset n p q a b c) =
      of (arcAt U a ⟨b,by omega⟩ c) - of (arcAt U a ⟨b.val+1,by omega⟩ c) := by
  unfold cell arcAt
  rw [show offset n p q a b c + n*q = offset n p q a (b.val+1) c by unfold offset;ring]

theorem slope_jump (B b : Fin (p-1)) :
    (RudolphHandles5Probe.slope p B b:ℝ) - RudolphHandles5Probe.slope p B (b.val+1) =
      if b = B then (p:ℝ) else 0 := by
  unfold RudolphHandles5Probe.slope
  by_cases e : b = B
  · simp [e]
    ring
  by_cases h : b.val ≤ B.val
  · simp only [ite_eq_left h,ite_eq_left (show b.val+1 ≤ B.val by omega),ite_eq_right e,sub_self]
  simp only [ite_eq_right h,ite_eq_right (show ¬ b.val+1 ≤ B.val by omega),ite_eq_right e,sub_self]

set_option maxHeartbeats 1400000 in
theorem diagonal : Diagonal_Stmt := by
  intro Y _ _ N S D f U num placed x
  obtain ⟨i,a,B,C⟩ := x
  have hp := lt_of_lt_of_le (by decide : 0 < 2) (num.size i).1
  have hq := hp.trans (num.size i).2
  obtain ⟨z,ι,hz,inj,op,incl,avoid⟩ := placed i a
  obtain ⟨F,rims,read⟩ := probe hp hq (num.coprime i) z hz B C
  let _ := compact (D.p i) (D.q i)
  obtain ⟨G,on,off⟩ := extend ι inj F (fun x h => rims x (by_contra fun k => h (op x k)))
  have real (b c) : turnRead G (of (arcAt (U i) a b c)) =
      (if c = C then (RudolphHandles5Probe.slope (D.p i) B b:ℝ) else 0) * (2*Real.pi) := by
    obtain ⟨u,h,hu⟩ := read b c
    rw [← h]
    apply turn_arc
    intro t
    obtain ⟨x,he,ex⟩ := incl b c t
    rw [← ex,on,hu _ _ he]
  refine ⟨G,?_⟩
  rintro ⟨j,d,b,c⟩
  change turnRead G (cell (U j) (offset _ _ _ d b c)) = _
  rw [cellDiff,map_sub]
  by_cases id : (i,a.val) = (j,d.val)
  · obtain ⟨rfl,e⟩ := Prod.mk.inj id
    obtain rfl := Fin.ext e
    rw [real,real,← sub_mul]
    by_cases hc : c = C
    · subst c
      simp only [ite_true,slope_jump]
      by_cases hb : b = B <;> simp [hb]
    have ne : (⟨i,a,b,c⟩ : Crop D) ≠ ⟨i,a,B,C⟩ := by simp [hc]
    rw [ite_eq_right ne,ite_eq_right hc,ite_eq_right hc,sub_self,zero_mul]
  have zero (v w) : turnRead G (of (arcAt (U j) d v w)) = 0 := by
    rw [turn_arc _ _ (ContinuousMap.const I 0) (fun t => (off _ (avoid j d id v w t)).trans cis_zero.symm)]
    simp
  have ne : (⟨j,d,b,c⟩ : Crop D) ≠ ⟨i,a,B,C⟩ := by
    intro eq
    exact id (congrArg (fun x : Crop D => (x.1,x.2.1.val)) eq.symm)
  rw [ite_eq_right ne,zero,zero,sub_zero]

theorem rank : Rank_Stmt := by
  intro Y _ _ N S D f U num placed a w e x
  obtain ⟨F,hF⟩ := diagonal num placed x
  have eq : turnRead F (boundary2 w) = 0 := by
    rw [turnRead,AddMonoidHom.comp_apply,← natural₂,RudolphMeridianLog.cycles]
  rw [e,map_sum] at eq
  simp only [map_zsmul,hF,zsmul_eq_mul,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true] at eq
  have hp := lt_of_lt_of_le (by decide : 0 < 2) (num.size x.1).1
  have nz : (D.p x.1:ℝ) * (2 * Real.pi) ≠ 0 := by positivity
  exact_mod_cast (mul_eq_zero.mp eq).resolve_right nz

end Frontier.RudolphHandles5Rank
end
