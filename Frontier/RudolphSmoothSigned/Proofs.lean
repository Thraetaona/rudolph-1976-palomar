module

public import Frontier.RudolphSmoothSigned.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped Classical
open Frontier.RudolphSmooth
open Frontier.RudolphSmoothBranch Frontier.RudolphSmoothSheets
open Frontier.RudolphSmoothDetour Frontier.RudolphSmoothIdentify
open Frontier.RudolphFinish Frontier.RudolphTrace
open Frontier.RudolphSmoothProfile Frontier.RudolphTowers Frontier.RudolphWinding
open Frontier.RudolphZRoots Frontier.RudolphXPage
open Frontier.RudolphSmoothForest Frontier.RudolphYLine

namespace Frontier.RudolphSmoothSigned

theorem signed : Signed_Stmt := by
  intro n m K idx pos h hn
  let r := fun i => Classical.choice (representative (K i) (h i) (hn i))
  let s := fun j => spine (r (idx j)).ts
  have good (j) := ordered _ _ _ (r (idx j)).tower (r (idx j)).nonempty
  obtain ⟨N,S,D,sn,⟨label⟩⟩ := assemble s pos (fun j => (good j).1)
  have eq (j) : instructions (profile D (label.root j).val) = RudolphSmoothDetour.code (r (idx j)).ts := by
    rw [label.readback]
    exact (good j).2
  obtain ⟨build,b⟩ := classify
  have use (j) : Isotopic (K (idx j)) (build (instructions (profile D (label.root j).val))) := by
    rw [eq]
    exact (b _ _ (r (idx j)).model).2.1
  refine ⟨⟨r,N,S,D,sn,label,eq,⟨label.root,label.rootSign,build,use⟩,rfl,?_⟩⟩
  intro j ρ r' g b'
  obtain ⟨kn,i,nk,ni⟩ := (r (idx j)).isotopy ρ g
  cases p : pos j
  · simpa only [occurrence,p,Bool.false_eq_true,ite_false] using! And.intro nk ni
  · simpa only [occurrence,p,ite_true] using! And.intro kn i

private lemma allowed {ℓ S : ℕ} (h : 3 < ℓ) (cong : (ℓ : ZMod S) = -1) :
    (2 : ZMod ℓ) ≠ 0 ∧ (S : ZMod ℓ) ≠ 0 := by
  constructor
  · intro e
    have d := (ZMod.natCast_eq_zero_iff 2 ℓ).mp (by simpa using e)
    have := Nat.le_of_dvd (by decide) d
    omega
  intro e
  have d := (ZMod.natCast_eq_zero_iff S ℓ).mp e
  have b : S ∣ ℓ + 1 := (ZMod.natCast_eq_zero_iff _ _).mp (by rw [Nat.cast_add_one,cong,neg_add_cancel])
  have z : ℓ ∣ 1 := (Nat.dvd_add_right (dvd_refl ℓ)).mp (d.trans b)
  have := Nat.le_of_dvd (by decide) z
  omega

private lemma same {N : ℕ} {D : Forest N} {k : Type} [Field k] (z : k)
    (match' : ∀ a b : Ix D, z ^ a.2.val = z ^ b.2.val → a.2.val = b.2.val)
    (a b : Ix D) (h : a.1 = b.1) (e : z ^ a.2.val = z ^ b.2.val) : a = b := by
  have q := match' a b e
  rcases a with ⟨i,u⟩
  rcases b with ⟨j,v⟩
  change i = j at h
  subst j
  exact congrArg (Sigma.mk i) (Subtype.ext q : u = v)

theorem split : Split_Stmt := by
  intro n m K a idx pos h hn distinct countEq
  obtain ⟨G⟩ := signed K idx pos h hn
  obtain ⟨ℓ,p,hl,c,ζ,zs,close⟩ := finish G.S G.nz
  have num : Numeric G.D G.S := G.label.numeric G.D.block
  obtain ⟨cb,faith,rev,ins,recip,frob⟩ := roots G.D G.S G.nz num ℓ c ζ zs
  obtain ⟨two,non⟩ := allowed hl c
  refine ⟨G,ℓ,p,hl,c,two,non,ζ,zs,cb,faith,rev,ins,recip,frob,?_⟩
  intro k X Y Z B R C I A L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ω f P cp nd fix stable sym spl D ret
  let b := Classical.choose (blocks G.D (LinearMap.range f))
  have ok : Numeric D G.S := G.label.numeric b
  obtain ⟨rev',ins',_,frob',apply'⟩ := close D ok
  have revEq : rev' = rev := by
    apply Equiv.ext
    intro i
    exact same (D := G.D) ζ faith (rev' i) (rev i) ((ins' i).trans (ins i).symm)
      ((frob' i).symm.trans (frob i))
  rw [revEq] at apply'
  have color : ∀ i j, D.block i = D.block j ↔
      ∀ x, preserves D (LinearMap.range f) x → x i = x j :=
    Classical.choose_spec (blocks G.D (LinearMap.range f))
  obtain ⟨pa,co,end'⟩ := apply' ω f P cp nd fix stable sym spl color ret
  let nm : Names D K idx pos := ⟨G.names.root,G.names.sign,G.names.build,G.names.knot⟩
  exact ⟨pa,co,end' K a idx pos distinct nm countEq⟩

end Frontier.RudolphSmoothSigned
end
