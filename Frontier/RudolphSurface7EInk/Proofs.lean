module

public import Frontier.RudolphSurface7EInk.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphZHolonomy
open scoped Classical unitInterval
namespace Frontier.RudolphSurface7EInk
open Frontier.RudolphSurface7AGrid Frontier.RudolphSurface6CPaths
  Frontier.RudolphSurface6KPath Frontier.RudolphSurface6LGraph
  Frontier.RudolphSurface6AWord
open Frontier.RudolphSurface7BTree
open Frontier.RudolphSurface7CTour
open Frontier.RudolphSurface7DCollect Frontier.RudolphSurface6EScan Frontier.RudolphSurface6BArea
variable {k : Type} [Field k]
variable {α : Type} {p q : ℕ} {Q Y : Type} [AddGroup Q] [TopologicalSpace Y] {x y z : Y}


theorem two (F : ℕ → List α) (n i j : ℕ) (hi : i < j) (hj : j < n)
    (off : ∀ b, b < n → b ≠ i → b ≠ j → F b = []) :
    (List.range n).flatMap F = F i ++ F j := by
  have aux (a : ℕ) (ha : a ≤ n) :
      (List.range a).flatMap F = (if i < a then F i else []) ++ (if j < a then F j else []) := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,ih (by omega)]
      by_cases l : a = i
      · subst a
        simp [not_lt.mpr hi.le,not_le.mpr hi]
      by_cases r : a = j
      · subst a
        simp [hi,hi.trans (Nat.lt_succ_self _)]
      rw [off a ha l r,List.append_nil]
      simp only [show i < a+1 ↔ i < a by omega,show j < a+1 ↔ j < a by omega]
  rw [aux n le_rfl,ite_eq_left (hi.trans hj),ite_eq_left hj]

theorem flip (m : α → Ink) (L : List (Dart α)) :
    see m (back L) = ((see m L).map Neg.neg).reverse := by
  induction L with
  | nil => rfl
  | cons d L ih =>
    have e : back (d::L) = back L ++ [rev d] := by simp [back]
    rw [e,show see m (back L ++ [rev d]) = see m (back L) ++ see m [rev d] by
      simp [see],ih]
    by_cases eq : Frontier.RudolphSurface6AWord.read m d = 0 <;> simp [see,eq]

theorem zeroSee (m : α → Ink) (L : List (Dart α)) (h : ∀ d ∈ L, m d.1 = 0) :
    see m L = [] := by
  unfold see
  rw [List.filter_eq_nil_iff]
  intro x hx
  rcases List.mem_map.mp hx with ⟨d,hd,rfl⟩
  simp [Frontier.RudolphSurface6AWord.read,h d hd]

theorem negative (hp : 2 ≤ p) (hq : p < q) :
    see (mark p q) (back (line q (p-1))) = [-red,-blue] := by
  let F (c : ℕ) := see (mark p q) [((p-1,c),true)]
  have desc : see (mark p q) (line q (p-1)) = (List.range (q-1)).flatMap F := by
    have eq : line q (p-1) = (List.range (q-1)).flatMap fun c => [((p-1,c),true)] := by
      rw [line,ite_eq_right (show p-1 ≠ 0 by omega),← List.flatMap_singleton' ((List.range _).map _),
        List.flatMap_map]
    rw [eq];simp only [see,List.map_flatMap,List.filter_flatMap,F]
  rw [flip,desc,two F _ 0 (q-p) (by omega) (by omega) (by
    intro c _ c0 c1;simp [F,see,Frontier.RudolphSurface6AWord.read,mark,c0,c1])]
  simp [F,see,Frontier.RudolphSurface6AWord.read,mark,show (0:ℕ) ≠ q-p by omega,blue,red]

theorem steps (hp : 2 ≤ p) (hq : p < q) (co : p.Coprime q) :
    ∃ i j : ℕ, i < j ∧ j < p*q-1 ∧
      (i%p,i%q) = (p-1,q-p) ∧ (j%p,j%q) = (p-1,0) ∧
      ((p*q-1)%p,(p*q-1)%q) = (p-1,q-1) := by
  have pp : 0 < p := by omega
  have qq : 0 < q := by omega
  have pqp := Nat.mul_pos pp qq
  have endmod {b : ℕ} (hb : 0 < b) (d : b ∣ p*q) : (p*q-1)%b = b-1 := by
    have h : p*q-1 ≡ b-1 [MOD b] := by
      apply Nat.ModEq.add_right_cancel' 1
      rw [Nat.sub_add_cancel pqp,Nat.sub_add_cancel hb]
      exact (Nat.modEq_zero_iff_dvd.mpr d).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl b)).symm
    exact Eq.trans h (Nat.mod_eq_of_lt (by omega))
  have eq := endmod qq (dvd_mul_left q p)
  let j := Nat.chineseRemainder co (p-1) 0
  have lt : j.val < p*q := Nat.chineseRemainder_lt_mul co _ _ pp.ne' qq.ne'
  have jp : j.val%p = p-1 := Eq.trans j.property.1 (Nat.mod_eq_of_lt (by omega))
  have jq : j.val%q = 0 := Eq.trans j.property.2 (Nat.zero_mod q)
  have pq : q ≤ j.val := by
    apply Nat.le_of_dvd _ (Nat.modEq_zero_iff_dvd.mp j.property.2)
    by_contra! e
    rw [show j.val = 0 by omega,Nat.zero_mod] at jp
    omega
  have jq' : j.val ≠ p*q-1 := fun h => by rw [h,eq] at jq;omega
  have im : j.val-p ≡ j.val [MOD p] := by
    apply Nat.ModEq.add_right_cancel' p
    rw [Nat.sub_add_cancel (by omega)]
    show j.val%p = (j.val+p)%p
    simp
  have iq : j.val-p ≡ q-p [MOD q] := by
    apply Nat.ModEq.add_right_cancel' p
    rw [Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega)]
    exact Eq.trans jq (Nat.mod_self _).symm
  exact ⟨j.val-p,j.val,by omega,by omega,
    Prod.ext (Eq.trans im jp) (Eq.trans iq (Nat.mod_eq_of_lt (by omega))),
    Prod.ext jp jq,Prod.ext (endmod pp (dvd_mul_right p q)) eq⟩

theorem ink : Ink_Stmt := by
  intro p q hp hq co
  have pp : 0 < p := by omega
  have qq : 0 < q := by omega
  obtain ⟨i,j,hij,hj,ei,ej,last⟩ := steps hp hq co
  let F (l : ℕ) := see (mark p q) (cut q (l%p,l%q))
  have uni (a b : ℕ) (ha : a < p*q) (hb : b < p*q)
      (ep : a%p = b%p) (eq : a%q = b%q) : a = b :=
    ((Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨ep,eq⟩).eq_of_lt_of_lt ha hb
  have off (b : ℕ) (hb : b < p*q-1) (bi : b ≠ i) (bj : b ≠ j) : F b = [] := by
    unfold F
    by_cases d : b%p = p-1
    · have n (l c : ℕ) (hl : l < p*q) (e : (l%p,l%q) = (p-1,c)) (ne : b ≠ l) : b%q ≠ c :=
        fun h => ne (uni b l (by omega) hl (d.trans (Prod.mk.inj e).1.symm) (h.trans (Prod.mk.inj e).2.symm))
      simp [cut,n _ _ (by omega) last (by omega),d,show p-1 ≠ 0 by omega,
        see,Frontier.RudolphSurface6AWord.read,mark,n _ _ (by omega) ei bi,n _ _ (by omega) ej bj]
    apply zeroSee
    intro z hz
    by_cases a : b%p = 0
    · simp [cut,a,back,line] at hz
    simp only [cut,line,ite_eq_right a,back] at hz
    split at hz
    · simp only [List.mem_reverse,List.mem_map] at hz
      obtain ⟨_,⟨c,_,rfl⟩,rfl⟩ := hz
      simp [mark,rev,d]
    · obtain rfl := List.mem_singleton.mp hz
      simp [mark,d]
  have hit : see (mark p q) (letters p q) = [red,blue,-red,-blue] := by
    have e : see (mark p q) (letters p q) = (List.range (p*q)).flatMap F := by
      simp only [letters,tour,List.flatMap_map,see,List.map_flatMap,List.filter_flatMap,F]
    have lastL : List.range (p*q) = List.range (p*q-1) ++ [p*q-1] := by
      rw [← List.range_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (Nat.mul_pos pp qq)]
    rw [e,lastL,List.flatMap_append,List.flatMap_singleton,two F _ i j hij hj off]
    have fn : F (p*q-1) = [-red,-blue] := by
      unfold F;rw [last,cut,ite_eq_left rfl,negative hp hq]
    rw [fn]
    unfold F
    rw [ei,ej]
    simp [cut,show q-p ≠ q-1 by omega,show (0:ℕ) ≠ q-1 by omega,show p-1 ≠ 0 by omega,
      see,Frontier.RudolphSurface6AWord.read,mark,show (0:ℕ) ≠ q-p by omega,blue,red]
  exact ⟨hit,by rw [flip,hit];simp⟩

theorem cellBound {s : Bool} (hp : 0 < p) (hq : 0 < q) (co : p.Coprime q)
    {d : Dart Cell} (h : d ∈ signed s (letters p q)) : d.1.1 < p ∧ d.1.2+1 < q := by
  have t := (tourFacts hp hq co).2.2.2.2
  cases s
  · exact (t d h).2
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h)
  exact (t w hw).2

theorem charge : Charge_Stmt := by
  intro Q k _ _ p q hp hq co u v e g s live read
  let m (z : Q) := if u z = 1 then red else if v z = 1 then blue else 0
  let key (d : Cell) := if live then mark p q d else 0
  let L := signed s (letters p q)
  let f := glyph q e g
  have rule (d : Dart Cell) (h : d ∈ L) :
      m (f d.1) = key d.1 ∧ u (f d.1) = (key d.1).1 ∧ v (f d.1) = (key d.1).2 ∧
      ((key d.1).1 = 0 ∨ (key d.1).2 = 0) := by
    obtain ⟨hb,hc⟩ := cellBound (by omega : 0 < p) (by omega) co (s := s) h
    have r : u (f d.1) = (key d.1).1 ∧ v (f d.1) = (key d.1).2 := read _ _ hb hc
    have k0 : key d.1 = red ∨ key d.1 = blue ∨ key d.1 = 0 := by
      unfold key mark
      split_ifs <;> simp
    refine ⟨?_,r.1,r.2,?_⟩
    · unfold m
      rw [r.1,r.2]
      rcases k0 with h|h|h <;> simp [h,red,blue]
    rcases k0 with h|h|h <;> simp [h,red,blue]
  have fol : Follows u v m (script p q e g s) := by
    intro d hd
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hd
    change u (f w.1) = (m (f w.1)).1 ∧ v (f w.1) = (m (f w.1)).2 ∧ _
    rw [(rule w hw).1]
    exact (rule w hw).2
  have look : scan m (script p q e g s) = see key L := by
    unfold scan see script paint
    rw [List.map_map]
    apply congrArg (List.filter (· != 0))
    apply List.map_congr_left
    intro d hd
    simp only [Function.comp_apply,Frontier.RudolphSurface6AWord.read,show m (glyph q e g d.1) = key d.1 from (rule d hd).1]
  rw [score fol,look]
  by_cases active : live = true
  · rw [show key = mark p q by funext d; simp [key,active]]
    obtain ⟨fwd,rev⟩ := ink hp hq co
    cases s
    · change (bill (see (mark p q) (letters p q)):k) = _
      rw [fwd];simp [active,bill,red,blue]
    change (bill (see (mark p q) (back (letters p q))):k) = _
    rw [rev];simp [active,bill,red,blue]
  rw [zeroSee _ _ (by intros; simp [key,active])]
  simp [bill,active]

end Frontier.RudolphSurface7EInk
end

