module

public import Frontier.RudolphTrace8F.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 3800000
noncomputable section
open Frontier.RudolphXHodge Frontier.RudolphHandles5Metric Module Function
open scoped Classical
namespace Frontier.RudolphTrace8F
open Frontier.RudolphTrace8A Frontier.RudolphTrace8B
variable {E : Type} [AddCommGroup E] [Module ℝ E]
open Frontier.RudolphTrace8Corners Frontier.RudolphTrace8D
variable {G : Type} [Group G] {g : Ambient E}
open Frontier.RudolphTrace8E


def double (g : Ambient E) : Ambient (E × E) where
  b := plus g.b (-g.b)
  sym := fun x y => congrArg₂ (fun a b : ℝ => a + -b) (g.sym x.1 y.1) (g.sym x.2 y.2)
  nd := by
    constructor
    · intro x hx
      apply Prod.ext
      · apply g.nd.1
        intro y
        have h : g.b x.1 y + -g.b x.2 0 = 0 := hx (y,0)
        simpa using h
      apply g.nd.1
      intro y
      have h : g.b x.1 0 + -g.b x.2 y = 0 := hx (0,y)
      simpa using h
    intro y hy
    apply Prod.ext
    · apply g.nd.2
      intro x
      have h : g.b x y.1 + -g.b 0 y.2 = 0 := hy (x,0)
      simpa using h
    apply g.nd.2
    intro x
    have h : g.b 0 y.1 + -g.b x y.2 = 0 := hy (0,x)
    simpa using h
  u := g.u.prodMap g.u
  iso := fun x y => congrArg₂ (fun a b : ℝ => a + -b) (g.iso x.1 y.1) (g.iso x.2 y.2)
  period := by
    obtain ⟨n,pos,h⟩ := g.period
    refine ⟨n,pos,?_⟩
    apply LinearMap.ext
    intro x
    exact Prod.ext (RudolphTrace8Corners.powers g.u (g.u.prodMap g.u) Prod.fst (fun _ => rfl) h x)
      (RudolphTrace8Corners.powers g.u (g.u.prodMap g.u) Prod.snd (fun _ => rfl) h x)

def sheet (S : Motion G g) (a : G) : Face (double g) where
  L := { carrier := {v | v.2 = S.P a v.1}
         zero_mem' := (S.P a).map_zero.symm
         add_mem' := by
           intro x y hx hy
           exact (congrArg₂ (· + ·) (show x.2 = _ from hx) (show y.2 = _ from hy)).trans
             ((S.P a).map_add _ _).symm
         smul_mem' := by
           intro c x hx
           exact (congrArg (c • ·) (show x.2 = _ from hx)).trans ((S.P a).map_smul _ _).symm }
  self := by
    ext x
    constructor
    · intro hx
      change x.2 = S.P a x.1
      apply sub_eq_zero.mp
      apply g.nd.2
      intro t
      obtain ⟨y,rfl⟩ := (S.P a).surjective t
      have h : g.b y x.1 - g.b (S.P a y) x.2 = 0 := hx (y,S.P a y) rfl
      rw [map_sub,S.keep,← sub_eq_zero.mp h,sub_self]
    intro hx y hy
    change g.b y.1 x.1 - g.b y.2 x.2 = 0
    rw [show y.2 = S.P a y.1 from hy,show x.2 = S.P a x.1 from hx,S.keep,sub_self]
  stable := by
    intro x hx
    change g.u x.2 = S.P a (g.u x.1)
    rw [show x.2 = S.P a x.1 from hx,S.comm]

def frame (S : Motion G g) : Orbit G (double g) where
  face := sheet S
  move a := (LinearEquiv.refl ℝ E).prodCongr (S.P a)
  transport := by
    intro a b x
    change S.P a x.2 = S.P (a*b) x.1 ↔ x.2 = S.P b x.1
    rw [map_mul]
    exact (S.P a).injective.eq_iff
  iso := by
    intro a x y
    change g.b x.1 y.1 - g.b (S.P a x.2) (S.P a y.2) = _
    rw [S.keep]
    rfl
  comm := fun a x => Prod.ext rfl (S.comm a x.2)

theorem graph : Graph_Stmt := by
  intro E G _ _ _ g S
  exact ⟨double g,fun _ _ => rfl,fun _ => rfl,frame S,fun _ _ => Iff.rfl⟩

variable {S : Motion G g} (M : Graph S) (a : G) (j : ℕ)

lemma telescopes (x : E) :
    S.P a (series S a j x) - series S a j x = S.P (a*a^j) x - x := by
  induction j with
  | zero =>
    simp only [series,zero_add,Finset.sum_range_one,pow_zero,map_one,mul_one]
    rfl
  | succ j ih =>
    have h : series S a (j+1) x = series S a j x + S.P (a^(j+1)) x := by
      unfold series
      rw [Finset.sum_range_succ]
      rfl
    rw [h,map_add,add_sub_add_comm,ih,show a*a^j = a^(j+1) from (pow_succ' _ _).symm]
    change S.P (a ^ (j+1)) x - x + (S.P a (S.P (a^(j+1)) x) - S.P (a^(j+1)) x) = _
    rw [map_mul]
    change _ = S.P a (S.P (a^(j+1)) x) - x
    abel

abbrev Fan := ↥(tri (M.R.face 1) (M.R.face a) (M.R.face (a*a^j)))

def tail : Fan M a j →ₗ[ℝ] E where
  toFun x := x.val.2.2.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma onto : Surjective (tail M a j) := by
  intro x
  let z := series S a j x
  refine ⟨⟨((z-x,z-x),(-z,S.P a (-z)),(x,S.P (a*a^j) x)),
    (M.chart _ _).mpr ?_,(M.chart _ _).mpr rfl,(M.chart _ _).mpr rfl,?_⟩,rfl⟩
  · rw [map_one]; rfl
  apply Prod.ext
  · change z - x + -z + x = 0
    abel
  change z - x + S.P a (-z) + S.P (a*a^j) x = 0
  have h : S.P a z = S.P (a*a^j) x - x + z := sub_eq_iff_eq_add.mp (telescopes a j x)
  rw [map_neg,h]
  abel

lemma closure (x : Fan M a j) :
    x.val.1.1 + x.val.2.1.1 + x.val.2.2.1 = 0 ∧
    x.val.1.1 + S.P a x.val.2.1.1 + S.P (a*a^j) x.val.2.2.1 = 0 := by
  refine ⟨congrArg Prod.fst x.property.2.2.2,?_⟩
  have h : x.val.1.2 + x.val.2.1.2 + x.val.2.2.2 = 0 := congrArg Prod.snd x.property.2.2.2
  rw [(M.chart _ _).mp x.property.1,(M.chart _ _).mp x.property.2.1,
    (M.chart _ _).mp x.property.2.2.1,map_one] at h
  exact h

lemma subtract (x : Fan M a j) :
    S.P a x.val.1.1 - x.val.1.1 = S.P a (S.P (a^j) x.val.2.2.1 - x.val.2.2.1) := by
  obtain ⟨e,f⟩ := closure M a j x
  have e' := congrArg (S.P a) e
  rw [map_add,map_add,map_zero] at e'
  rw [map_mul] at f
  rw [map_sub]
  change x.val.1.1 + S.P a x.val.2.1.1 + S.P a (S.P (a^j) x.val.2.2.1) = 0 at f
  rw [add_assoc] at e' f
  rw [eq_neg_of_add_eq_zero_left e',eq_neg_of_add_eq_zero_left f]
  abel

lemma unchanged (y : Fan M a j) :
    S.P (a^j) (y.val.2.1.1 + series S a j y.val.2.2.1) =
      y.val.2.1.1 + series S a j y.val.2.2.1 := by
  obtain ⟨e,f⟩ := closure M a j y
  let t := y.val.2.1.1 + series S a j y.val.2.2.1
  have k : S.P a t = t := by
    unfold t
    rw [map_add,sub_eq_iff_eq_add.mp (telescopes a j y.val.2.2.1)]
    rw [add_assoc] at e f
    have eq := (eq_neg_of_add_eq_zero_right f).trans (eq_neg_of_add_eq_zero_right e).symm
    rw [show S.P a y.val.2.1.1 = y.val.2.1.1 + y.val.2.2.1 - S.P (a*a^j) y.val.2.2.1 from
      eq_sub_of_add_eq eq]
    abel
  have aux (m : ℕ) : S.P (a^m) t = t := by
    induction m with
    | zero => rw [pow_zero,map_one];rfl
    | succ m ih =>
      rw [pow_succ',map_mul]
      change S.P a (S.P (a^m) t) = _
      rw [ih,k]
  exact aux j

lemma recognize (x y : Fan M a j) :
    area (M.R.face 1) (M.R.face a) (M.R.face (a*a^j)) x y =
      chord S a j (tail M a j x) (tail M a j y) := by
  change M.h.b x.val.1 y.val.2.1 = g.b (x.val.2.2.1 - S.P (a^j) x.val.2.2.1)
    (series S a j y.val.2.2.1)
  rw [M.pairing,(M.chart _ _).mp x.property.1,map_one,(M.chart _ _).mp y.property.2.1]
  change g.b x.val.1.1 y.val.2.1.1 - g.b x.val.1.1 (S.P a y.val.2.1.1) = _
  rw [← S.keep a x.val.1.1 y.val.2.1.1,← LinearMap.sub_apply,← map_sub,
    subtract M a j x,S.keep,map_sub,LinearMap.sub_apply,map_sub,LinearMap.sub_apply]
  have eq := S.keep (a^j) x.val.2.2.1 (y.val.2.1.1 + series S a j y.val.2.2.1)
  rw [unchanged M a j y,map_add,map_add] at eq
  linarith

theorem power : Power_Stmt := by
  intro E G _ _ _ _ g S M a j
  let t := turn (M.R.face 1) (M.R.face a) (M.R.face (a*a^j))
  have h := triangle (M.R.face 1) (M.R.face a) (M.R.face (a*a^j))
  have c (x : Fan M a j) : g.u (tail M a j x) = tail M a j (t x) :=
    (congrArg Prod.fst (M.act x.val.2.2)).symm
  have act : Action (chord S a j) g.u := by
    refine ⟨?_,?_,g.period⟩
    · intro x y
      obtain ⟨x,rfl⟩ := onto M a j x
      obtain ⟨y,rfl⟩ := onto M a j y
      rw [← recognize,← recognize,h.skew]
    intro x y
    obtain ⟨x,rfl⟩ := onto M a j x
    obtain ⟨y,rfl⟩ := onto M a j y
    rw [c,c,← recognize,← recognize]
    exact h.keep _ _
  refine ⟨act,?_⟩
  exact (descent (realization act) (realization h) (tail M a j) c
    (fun x y => (recognize M a j x y).symm) (fun z _ => onto M a j z)).symm

theorem actual : Local_Stmt := by
  intro E G _ _ _ _ _ g S M a b m n k hm hn hk pa pb pc
  have term (x : G) (d : ℕ) : mean M.R x d = localTerm S x d := by
    unfold mean localTerm
    simp only [(power M _ _).2]
  rw [RudolphTrace8E.powers M.R a b m n k hm hn hk pa pb pc,term,term,term]

end Frontier.RudolphTrace8F
end
