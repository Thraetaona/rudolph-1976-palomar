module

public import Frontier.RudolphZEnds.Statements
public import Frontier.RudolphReduction.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphZEnds
open Frontier.RudolphReduction

theorem escape : Escape_Stmt := by
  intro F U T H I _ _ _ _ _ _ _ _ d read side E z hs hc
  choose m hm using E.leave z hs
  obtain ⟨n,hn⟩ := (Set.finite_range m).bddAbove
  have test : ∀ i, E.test i (E.T^[n] z) = 0 :=
    fun i => hm i n (hn (Set.mem_range_self i))
  have hcl (b : ℕ) : d (E.T^[b] z) = 0 := by
    induction b with
    | zero => exact hc
    | succ b ih =>
      rw [Function.iterate_succ_apply']
      exact E.closed _ ih
  have back (b : ℕ) (h : read (E.T^[b] z) = 0) : read z = 0 := by
    induction b with
    | zero => exact h
    | succ b ih =>
      rw [Function.iterate_succ_apply'] at h
      exact ih (E.faithful _ (hcl b) h)
  exact back n (E.detect _ (hcl n) test)

theorem separation : Separation_Stmt := by
  intro F E H U T I _ _ _ _ _ _ _ _ _ _ Q y hy
  have h : Q.d (Q.cut (Q.rep y)) = Q.d (Q.cut (Q.rep y) - Q.rep y) := by
    rw [map_sub,Q.cycle,sub_zero]
  obtain ⟨a,ha,he⟩ := Q.pd _ (Q.left (Q.rep y)) _ (Q.right (Q.rep y)) h hy
  have hp := escape _ _ _ Q.above _ (Q.positive.sub_mem (Q.left (Q.rep y)) ha.1)
    (by rw [map_sub,he,sub_self])
  have hn := escape _ _ _ Q.below _ (Q.negative.sub_mem (Q.right (Q.rep y)) ha.2)
    (by rw [map_sub,he,← h,sub_self])
  rw [map_sub,sub_eq_zero] at hp
  rw [map_sub,map_sub,Q.sectionMap,← hp,sub_eq_zero] at hn
  exact (sub_eq_self.mp hn)

theorem duality : Duality_Stmt := by
  intro F E H U T I B D M N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q ω r δ exactAt S
  have dual : DualSequence ω (pairing Q) r δ := by
    refine ⟨exactAt,separation Q,?_⟩
    intro x v
    change ω (r x) v = Q.ev x (Q.d (Q.cut (Q.rep (δ v))))
    rw [S.leibniz _ (Q.cycle _), ← S.connecting,
      ← neg_neg (S.step2 (S.d1 (S.lift v))), ← S.anti, map_neg, S.integration,
      S.natural, S.fibers, neg_neg]
  exact ⟨dual,boundary _ _ _ _ dual⟩

end Frontier.RudolphZEnds
