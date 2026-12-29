module

public import Frontier.RudolphBookNodes.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex
open Frontier.RudolphPhase Frontier.RudolphFlight

open Frontier.RudolphPatternChart Frontier.RudolphBookGlue

open Frontier.RudolphPatternFlow Frontier.RudolphSmooth

open Frontier.RudolphBookSatellite Frontier.RudolphLongitude

open Frontier.RudolphBookBasis Frontier.RudolphSmoothBranch Frontier.RudolphSmoothBraids
open Frontier.RudolphSmoothProfile Filter Topology

open Frontier.RudolphBookNest Frontier.RudolphContact

open Frontier.RudolphNestedLead Frontier.RudolphDisplacement Frontier.RudolphCableChain
open Frontier.RudolphSmoothDetour

open Frontier.RudolphNestedLink
open scoped ComplexConjugate

open Frontier.RudolphSignedBook Frontier.RudolphDiskExterior Frontier.RudolphDiskGluing
open Frontier.RudolphCapPage

open Frontier.RudolphBookScale Frontier.RudolphBookTrace Frontier.RudolphBookSum
open Frontier.RudolphFilled

open Frontier.RudolphBookActual

open Frontier.RudolphBookAnnuli Frontier.RudolphTowers Frontier.RudolphSmoothSigned
namespace Frontier.RudolphBookNodes

private theorem ordered {a : ℕ → ℂ} {e l b : ℕ} {xs ts : List Stage}
    (h : Chain a xs e l b ts) :
    (∀ t ∈ ts, t.after < e) ∧ ts.Pairwise (fun t u => u.after < t.after) := by
  induction ts generalizing xs e l b with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨st,more⟩ := h
    obtain ⟨lt,p⟩ := ih more
    refine ⟨?_,List.pairwise_cons.mpr ⟨lt,p⟩⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl|q
    · exact st.drops
    exact (lt _ q).trans st.drops

open Frontier.RudolphZRoots Frontier.RudolphTrace
variable {N : ℕ} {F : Forest N} {S : ℕ} {s : List Stage}
    {i : Fin N} {xs ys : List Stage} {t : Stage}

/-- Identify the first larger-count node on the inside with its actual
outside neighbour. Repeated occurrences are distinguished by root. -/
private theorem adjacent (num : Numeric F S) (pw : s.Pairwise (fun t u => u.after < t.after))
    (profileEq : profile F (F.root i) = spine s)
    (eq : s = xs ++ t :: ys) (n : t.after = F.copies i) :
    oriented (F.positive (F.root i)) (velocity ys 0) = turns (F.incoming i) := by
  have node (u : Stage) (hu : u ∈ s) :
      ∃ j, F.root j = F.root i ∧ F.copies j = u.after ∧ F.p j = u.p ∧ F.q j = u.q := by
    have mem : row u ∈ profile F (F.root i) := by
      rw [profileEq,spine]
      exact List.mem_toFinset.mpr (List.mem_map_of_mem hu)
    obtain ⟨j,hj,h⟩ := Finset.mem_image.mp mem
    simp only [row,Prod.mk.injEq] at h
    exact ⟨j,(Finset.mem_filter.mp hj).2,h⟩
  subst s
  obtain ⟨_,tail,high⟩ := List.pairwise_append.mp pw
  obtain ⟨down,low⟩ := List.pairwise_cons.mp tail
  rcases num.step i with ⟨root,angle⟩|⟨j,same,step,_,angle,next⟩
  · have one : t.after = 1 := n.trans ((congrArg F.copies root).trans (num.top i).1)
    cases ys with
    | nil => simp [velocity,angle,turns,oriented]
    | cons u us =>
      obtain ⟨j,_,nj,_⟩ := node u (by simp)
      have hp := num.level j
      have lt := down u (by simp)
      omega
  · have lt : F.copies j < t.after := by
      rw [n,step]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left
        (show 1 < F.p j from (num.size _).1) (num.level j)
    have mem : (F.copies j,F.p j,F.q j) ∈ spine (xs ++ t :: ys) := by
      rw [← profileEq]
      exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,same⟩,rfl⟩
    obtain ⟨v,hv,ev⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
    have nv : v.after = F.copies j := congrArg Prod.fst ev
    have vy : v ∈ ys := by
      rcases List.mem_append.mp hv with vu|vu
      · have bad := high _ vu t (List.mem_cons_self)
        omega
      rcases List.mem_cons.mp vu with rfl|u
      · omega
      exact u
    cases ys with
    | nil => simp at vy
    | cons u us =>
      obtain ⟨k,hk,nk,pk,qk⟩ := node u (by simp)
      have uk : F.copies k < F.copies i := by rw [nk,← n]; exact down _ (by simp)
      have below : F.Below k i := ⟨hk.symm,uk.le⟩
      have ne : k ≠ i := fun e => uk.ne (congrArg F.copies e)
      have lower := (next k below ne).2
      have le : v.after ≤ u.after := by
        rcases List.mem_cons.mp vy with rfl|hv
        · exact le_rfl
        exact ((List.pairwise_cons.mp low).1 v hv).le
      have jk := num.unique j k (same.trans hk.symm) (by omega)
      rw [angle,jk,pk,qk]
      cases F.positive (F.root i) <;> simp [velocity,turns,oriented,neg_div]

theorem nodes : Nodes_Stmt := by
  intro n m K idx pos G X _ D H i
  let j := (G.label.number i).val.1
  let R := G.rep (idx j)
  have num : Numeric G.D G.S := G.label.numeric G.D.block
  have pr : profile G.D (G.D.root i) = spine R.ts := by
    rw [G.label.above,G.label.readback]
  have mem : (G.D.copies i,G.D.p i,G.D.q i) ∈ spine R.ts := by
    rw [← pr]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,rfl⟩
  obtain ⟨t,ht,h⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
  simp only [row,Prod.mk.injEq] at h
  obtain ⟨xs,ys,eq⟩ := List.mem_iff_append.mp ht
  have inc := adjacent num (ordered R.tower.1).2 pr eq h.1
  obtain ⟨C,pattern,emb⟩ := H j xs t ys eq
  have hn := num.level i
  have hp : 0 < G.D.p i := lt_of_lt_of_le (by decide : 0 < 2) (num.size i).1
  refine ⟨velocity ys 0,?_,?_⟩
  · rw [← h.1,← h.2.1,← h.2.2]
    exact annuli (h.1.symm ▸ hn) (h.2.1.symm ▸ hp)
      (by rw [h.2.1,h.2.2]; exact num.coprime _) pattern emb _
  intro r
  obtain ⟨a,b⟩ := endpoints (G.D.p i) (G.D.q i) (velocity ys 0) (G.D.positive (G.D.root i)) r
  refine ⟨fun e => (a e).trans inc,?_⟩
  intro e
  rw [b e,Frontier.RudolphTowers.Forest.outgoing]
  cases G.D.positive (G.D.root i) <;> simp [turns,oriented,neg_div]

end Frontier.RudolphBookNodes
end
