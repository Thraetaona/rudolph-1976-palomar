module

public import Frontier.RudolphLift.Statements
public import Mathlib.Tactic.Abel
public import Mathlib.Algebra.Group.Hom.End

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphLift

variable {P V : Type} [AddGroup P] [AddCommGroup V]
  {deg : P →+ ℤ} {t : P} {U : Action P V} {δ : AddMonoid.End V} {n : ℕ}

private lemma lift_layer (m : Meridian deg t) (h2 : H2Zero P) (f : Filtered U δ n)
    (j : ℕ) (c : P → P → V) (hc : Cocycle U c)
    (h : ∀ g k, (δ ^ (j+1)) (c g k) = 0) :
    ∃ b : P → V, b t = 0 ∧ ∀ g k, (δ ^ j) (c g k + b g + U.act g (b k) - b (g+k)) = 0 := by
  classical
  let L : AddSubgroup V := (δ ^ j).range ⊓ δ.ker
  have mem (g k : P) : (δ ^ j) (c g k) ∈ L := by
    refine ⟨⟨c g k,rfl⟩,?_⟩
    have hk := h g k
    rw [pow_succ'] at hk
    exact hk
  let d : P → P → L := fun g k => ⟨_,mem g k⟩
  have closed (g k r : P) : d g k + d (g+k) r = d k r + d g (k+r) := by
    apply Subtype.ext
    change (δ ^ j) (c g k) + (δ ^ j) (c (g+k) r) =
      (δ ^ j) (c k r) + (δ ^ j) (c g (k+r))
    rw [← map_add, hc, map_add, f.layer j g _ (h k r)]
  obtain ⟨q,hq⟩ := h2 d closed
  let y : P → L := fun g => q g - deg g • q t
  have yt : y t = 0 := by simp [y,m.one]
  have hy (g k : P) : y (g+k) = y g + y k + d g k := by
    simp only [y, hq, map_add, add_zsmul]
    abel
  have pre (g : P) : ∃ v : V, (δ ^ j) v = (y g : V) ∧ (g = t → v = 0) := by
    by_cases hg : g = t
    · subst g
      exact ⟨0, by simp [yt], fun _ => rfl⟩
    obtain ⟨v,hv⟩ := (y g).property.1
    exact ⟨v,hv,fun he => (hg he).elim⟩
  let b (g : P) := (pre g).choose
  have hb (g : P) : (δ ^ j) (b g) = (y g : V) := (pre g).choose_spec.1
  have kill (g : P) : (δ ^ (j+1)) (b g) = 0 := by
    rw [pow_succ']
    change δ ((δ ^ j) (b g)) = 0
    rw [hb]
    exact (y g).property.2
  refine ⟨b,(pre t).choose_spec.2 rfl,?_⟩
  intro g k
  rw [map_sub,map_add,map_add,f.layer j g _ (kill k),hb,hb,hb,hy]
  change (δ ^ j) (c g k) + (y g : V) + (y k : V) -
    ((y g : V) + (y k : V) + (δ ^ j) (c g k)) = 0
  abel

private lemma solve (m : Meridian deg t) (h2 : H2Zero P) (f : Filtered U δ n)
    (j : ℕ) (c : P → P → V) (hc : Cocycle U c) (h : ∀ g k, (δ ^ j) (c g k) = 0) :
    ∃ b, Primitive U c t b := by
  induction j generalizing c with
  | zero =>
    refine ⟨fun _ => 0,rfl,?_⟩
    intro g k
    have hz := h g k
    rw [pow_zero] at hz
    change c g k = 0 at hz
    simp [hz]
  | succ j ih =>
    obtain ⟨b,hb,he⟩ := lift_layer m h2 f j c hc h
    let r := fun g k => c g k + b g + U.act g (b k) - b (g+k)
    have closed : Cocycle U r := by
      intro g k v
      simp only [r, map_sub, map_add, U.law, add_assoc g k v]
      rw [show c g k = U.act g (c k v) + c g (k+v) - c (g+k) v from
        eq_sub_of_add_eq (hc g k v)]
      abel
    obtain ⟨e,et,ee⟩ := ih r closed he
    refine ⟨fun g => e g + b g, by simp [et,hb], ?_⟩
    intro g k
    dsimp only
    rw [ee, map_add]
    dsimp only [r]
    abel

private lemma unique (m : Meridian deg t) (f : Filtered U δ n) (u : P → V)
    (ht : u t = 0) (hu : ∀ g h, u (g+h) = u g + U.act g (u h))
    (j : ℕ) (kill : ∀ g, (δ ^ j) (u g) = 0) : ∀ g, u g = 0 := by
  induction j with
  | zero =>
    rw [pow_zero] at kill
    exact kill
  | succ j ih =>
    have add (g h : P) : (δ ^ j) (u (g+h)) = (δ ^ j) (u g) + (δ ^ j) (u h) := by
      rw [hu, map_add, f.layer j g _ (kill h)]
    let q : P →+ V := AddMonoidHom.mk' (fun g => (δ ^ j) (u g)) add
    exact ih (m.determines q (by change (δ ^ j) (u t) = 0; rw [ht,map_zero]))

theorem normalize : Normalize_Stmt := by
  intro G W _ _ deg t U δ n c m h2 f hc
  obtain ⟨b,hb⟩ := solve m h2 f n c hc (fun _ _ => f.nil _)
  refine ⟨b,hb,?_⟩
  intro e he
  have ht : e t - b t = 0 := by rw [he.1,hb.1,sub_self]
  have hu (g h : G) : e (g+h) - b (g+h) = e g - b g + U.act g (e h - b h) := by
    rw [he.2, hb.2, map_sub]
    abel
  funext g
  exact sub_eq_zero.mp (unique m f (fun x => e x - b x) ht hu n (fun _ => f.nil _) g)

theorem equivariant_lift : EquivariantLift_Stmt := by
  intro G E W _ _ _ deg t R U δ n a B m h2 f h
  let c := fun g k => B (a g) (R.act g (a k))
  have hc : Cocycle U c := by
    intro g k r
    simp only [c,h.crossed,R.law,map_add,AddMonoidHom.add_apply,h.equivariant]
    abel
  obtain ⟨b,hb,un⟩ := normalize deg t U δ n c m h2 f hc
  refine ⟨b,⟨hb,?_,?_⟩,fun e he => un e he.1⟩
  · intro g k hg _
    obtain ⟨rk,uk⟩ := h.onKer g hg
    rw [h.crossed, hb.2, rk, uk]
    simp only [c,rk,and_self]
  · intro g
    have ea := h.crossed (t+g-t) t
    have eb := hb.2 (t+g-t) t
    rw [sub_add_cancel, h.crossed t g] at ea
    rw [sub_add_cancel, hb.2 t g] at eb
    simp only [c,h.based,hb.1,map_zero,AddMonoidHom.zero_apply,add_zero,zero_add] at ea eb
    exact ⟨ea.symm, eb.symm⟩

end Frontier.RudolphLift
