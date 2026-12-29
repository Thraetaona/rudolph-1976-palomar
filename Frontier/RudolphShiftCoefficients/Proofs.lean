module

public import Frontier.RudolphShiftCoefficients.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphShiftCoefficients
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphSpace
  Frontier.RudolphShiftHomology FreeAddCommGroup
noncomputable section
variable {X : Type} [TopologicalSpace X] {A : Type} [AddCommGroup A]

theorem spokes [PathConnectedSpace X] (x : X) :
    ∃ s : C₀ X →+ C₁ X, ∀ c : C₁ X, boundary1 (s (boundary1 c)) = boundary1 c := by
  let s : C₀ X →+ C₁ X := lift fun y => of (PathConnectedSpace.somePath x y).toContinuousMap
  have eq (y : X) : boundary1 (s (of y)) = of y - of x := by
    simp only [s,boundary1,lift_apply_of]
    change of ((PathConnectedSpace.somePath x y) 1) -
      of ((PathConnectedSpace.somePath x y) 0) = _
    rw [Path.source,Path.target]
  have h : boundary1.comp (s.comp boundary1) = boundary1 := by
    apply lift_ext
    intro e
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
      show boundary1 (of e) = of (e 1) - of (e 0) from lift_apply_of _ _,
      map_sub,map_sub,eq,eq]
    abel
  exact ⟨s,DFunLike.congr_fun h⟩

theorem primitiveBase [PathConnectedSpace X] {x : X} (t : Path x x) (H : Integral t)
    (f : C₂ X →+ A) (hf : ∀ z, f (boundary3 z) = 0) :
    ∃ g : C₁ X →+ A, ∀ c, f c = g (boundary2 c) := by
  obtain ⟨s,hs⟩ := spokes x
  have ex (a : Edge X) : ∃ (n : ℤ) (y : C₂ X),
      boundary2 y = of a - s (boundary1 (of a)) - n • of t.toContinuousMap :=
    (H.one _ (by rw [map_sub,hs,sub_self])).exists
  choose n y hy using ex
  let Y : C₁ X →+ C₂ X := lift y
  let N : C₁ X →+ ℤ := lift n
  have eq (v : C₁ X) :
      boundary2 (Y v) = v - s (boundary1 v) - N v • of t.toContinuousMap := by
    induction v using FreeAddCommGroup.induction_on with
    | zero => simp
    | of a => simp only [Y,N,lift_apply_of,hy]
    | neg a h => simp only [map_neg,h,neg_smul]; abel
    | add a b ha hb => simp only [map_add,ha,hb,add_smul]; abel
  refine ⟨f.comp Y,?_⟩
  intro c
  have e := eq (boundary2 c)
  rw [zero₁,map_zero,sub_zero] at e
  have hN : N (boundary2 c) = 0 :=
    (H.one (boundary2 c) (zero₁ c)).unique ⟨_,e⟩ ⟨c,by simp⟩
  rw [hN,zero_smul,sub_zero] at e
  obtain ⟨z,hz⟩ := H.two (c - Y (boundary2 c)) (by rw [map_sub,e,sub_self])
  have r := hf z
  rw [hz,map_sub] at r
  exact sub_eq_zero.mp r

section
variable {B : Type}
private def signedSum (g : ℤ → C₀ B) : ℤ → C₀ B
  | .ofNat n => ∑ k ∈ Finset.range n, g ↑k
  | .negSucc n => -(∑ k ∈ Finset.range (n+1), g (.negSucc k))

private theorem successor (g : ℤ → C₀ B) (n : ℤ) :
    signedSum g (n+1) - signedSum g n = g n := by
  cases n with
  | ofNat n =>
    change signedSum g (.ofNat (n+1)) - signedSum g (.ofNat n) = _
    rw [signedSum,signedSum,Finset.sum_range_succ,add_sub_cancel_left]
    rfl
  | negSucc n =>
    cases n with
    | zero =>
      change signedSum g (.ofNat 0) - signedSum g (.negSucc 0) = _
      simp [signedSum]
    | succ n =>
      change signedSum g (.negSucc n) - signedSum g (.negSucc (n+1)) = _
      rw [signedSum,signedSum,Finset.sum_range_succ (fun k => g (.negSucc k)) (n+1)]
      abel

/-- Extend arbitrary cochains along the finite-difference operator without
assuming divisible coefficients or an extension principle. -/
theorem extend (step : B → B) (g : ℤ → B → B) (k : B → ℤ)
    (h₀ : ∀ x, g 0 x = x) (h₁ : ∀ n x, g n (step x) = g (n+1) x)
    (hk : ∀ x, k (step x) = k x + 1) (q : C₀ B →+ A) :
    ∃ Q : C₀ B →+ A, ∀ v, Q (FreeAddCommGroup.map step v - v) = q v := by
  let G (x : B) (n : ℤ) := of (g (n-k x) x)
  have same (x : B) : G (step x) = G x := by
    funext n
    dsimp [G]
    rw [h₁,hk,show n - (k x+1) + 1 = n - k x by abel]
  let P : C₀ B →+ C₀ B := lift fun x => signedSum (G x) (k x)
  have id : P.comp (FreeAddCommGroup.map step - AddMonoidHom.id _) = AddMonoidHom.id _ := by
    apply lift_ext
    intro x
    change P (of (step x) - of x) = of x
    rw [map_sub]
    simp only [P,lift_apply_of,same,hk,successor]
    change of (g (k x-k x) x) = _
    rw [sub_self,h₀]
  exact ⟨q.comp P,fun v => congrArg q (DFunLike.congr_fun id v)⟩

end

theorem coefficients : Coefficients_Stmt := by
  intro Y _ _ x t H deg ht Z R M _
  constructor
  · intro f q hf hq
    let : PathConnectedSpace Z.TotalSpace := R.connected
    obtain ⟨s,hs⟩ := spokes (⟨x,(0:ℤ)⟩ : Z.TotalSpace)
    refine ⟨f.comp s,?_⟩
    intro c
    obtain ⟨v,y,hv,he⟩ := (RudolphShiftHomology.shift t H deg ht Z R).1
      (c - s (boundary1 c)) (by rw [map_sub,hs,sub_self])
    have e := congrArg f he
    rw [map_sub,hq,hv,map_zero,map_sub,hf,sub_zero,map_sub] at e
    exact sub_eq_zero.mp e.symm
  · intro f q hf hq
    obtain ⟨Q,hQ⟩ := extend (fun e : Edge Z.TotalSpace => (translation R).comp e)
      (fun n e => (translate R n).comp e) (fun e => sheet Z (e 0))
      (fun e => ContinuousMap.ext fun u => atZero R (e u))
      (fun n e => ContinuousMap.ext fun u => after R n (e u))
      (fun e => sheetStep R (e 0)) q
    let F := f - Q.comp boundary2
    have fixed (y : C₂ Z.TotalSpace) : F (push₂ (translation R) y - y) = 0 := by
      change f _ - Q (boundary2 _) = 0
      rw [map_sub,hq,map_sub,natural₂]
      exact sub_eq_zero.mpr (hQ _).symm
    have vanish (y : C₂ Z.TotalSpace) (hy : push₂ (project Z) y = 0) : F y = 0 := by
      obtain ⟨v,hv⟩ := kernel R RudolphSmall.blow _ hy
      rw [← hv]
      exact fixed v
    choose liftTri hl using liftSimplex R RudolphSmall.blow
    let L : C₂ Y →+ C₂ Z.TotalSpace := FreeAddCommGroup.map liftTri
    have sec : (push₂ (project Z)).comp L = AddMonoidHom.id _ := by
      apply lift_ext
      intro y
      exact congrArg of (hl y)
    let G := F.comp L
    have pull (c : C₂ Z.TotalSpace) : G (push₂ (project Z) c) = F c := by
      apply sub_eq_zero.mp
      rw [show G _ = F (L (push₂ (project Z) c)) from rfl,← map_sub]
      apply vanish
      rw [map_sub,← AddMonoidHom.comp_apply,sec,AddMonoidHom.id_apply,sub_self]
    have closed (z : C₃ Y) : G (boundary3 z) = 0 := by
      obtain ⟨u,hu⟩ := liftChains (fun y : Tet Z.TotalSpace => (project Z).comp y)
        (liftSimplex R expandTet) z
      change push₃ (project Z) u = z at hu
      rw [← hu,natural₃,pull]
      change f (boundary3 u) - Q (boundary2 (boundary3 u)) = 0
      rw [hf,zero₂,map_zero,sub_zero]
    obtain ⟨g,hg⟩ := primitiveBase t H G closed
    refine ⟨g.comp (push₁ (project Z)) + Q,?_⟩
    intro c
    have eq := hg (push₂ (project Z) c)
    rw [pull,natural₂] at eq
    exact sub_eq_iff_eq_add.mp eq

end
end Frontier.RudolphShiftCoefficients
