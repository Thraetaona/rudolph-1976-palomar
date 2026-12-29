module

public import Frontier.RudolphLagFinish.Statements
public import Frontier.RudolphSmoothSigned.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open scoped Classical
namespace Frontier.RudolphLagFinish
open Frontier.RudolphSmooth Frontier.RudolphFinish Frontier.RudolphTrace
  Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots Frontier.RudolphXPage
  Frontier.RudolphSmoothForest Frontier.RudolphYLine Frontier.RudolphSmoothSigned
  Frontier.RudolphReduction Frontier.RudolphZSurface

/-- The transpose restricted to its image gives the algebraic sequence.
This construction makes no assertion about relative cohomology. -/
theorem seqOfLag {k V X : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup X] [Module k X] (ω : LinearMap.BilinForm k V) (f : X →ₗ[k] V)
    (lag : ω.orthogonal (LinearMap.range f) = LinearMap.range f) :
    let q := (LinearMap.comp ω f).flip
    DualSequence (Y := ↥(LinearMap.range q)) ω (LinearMap.range q).subtype.flip f q.rangeRestrict := by
  intro q
  refine ⟨?_,fun y hy => Subtype.ext (LinearMap.ext hy),fun _ _ => rfl⟩
  ext v
  rw [← lag,LinearMap.mem_ker]
  constructor
  · exact fun h => Subtype.ext (LinearMap.ext (fun x => h (f x) ⟨x,rfl⟩))
  · rintro h _ ⟨x,rfl⟩
    exact DFunLike.congr_fun (congrArg Subtype.val h) x

-- The same arithmetic as in SmoothSigned.split.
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

theorem select : Select_Stmt := by
  intro n m K a idx pos ha ht distinct counts
  obtain ⟨G⟩ := signed K idx pos ha ht
  obtain ⟨ℓ,p,hl,c,odd,ζ,zs⟩ := selection G.S G.nz
  have num : Numeric G.D G.S := G.label.numeric G.D.block
  obtain ⟨cb,faith,rev,ins,recip,frob⟩ := roots G.D G.S G.nz num ℓ c ζ zs
  obtain ⟨two,non⟩ := allowed hl c
  refine ⟨G,ℓ,p,ζ,rev,hl,c,two,non,zs,cb,faith,ins,recip,frob,?_⟩
  let k := GaloisField ℓ 2
  intro X _ _ ω f lag nd fix stable sym spl D ret
  have ok : Numeric D G.S := G.label.numeric (Classical.choose (blocks G.D (LinearMap.range f)))
  have color : ∀ i j, D.block i = D.block j ↔
      ∀ x, preserves D (LinearMap.range f) x → x i = x j :=
    Classical.choose_spec (blocks G.D (LinearMap.range f))
  have cable := (roots D G.S G.nz ok ℓ c ζ zs).1
  rcases detect D (fun a => orderOf (ζ ^ a)) ω f _ _ (fun b => ζ ^ b) rev (frobeniusEquiv k ℓ) odd cable (seqOfLag ω f lag)
    ⟨nd,faith,ins,recip,frob,fix,stable,sym,spl,color⟩ with good|⟨i,hi,bad⟩
  · let nm : Names D K idx pos := ⟨G.names.root,G.names.sign,G.names.build,G.names.knot⟩
    refine ⟨good.1,good.2,fun j => ?_⟩
    rw [← counts j]
    exact byType D K idx pos distinct nm good.1 j
  exfalso
  apply exclude D _ i ℓ G.S (ret i hi)
  intro R A W _ _ _ _ _ _ _ s r T P hs hd hc E B Y H _ _ _ _ _ _ _ _ _ _ b J U hnd comp cut
  rw [sum_angles ok c hd hc P]
  exact bad ℓ hl s T P.actions hs b J U hnd comp cut

end Frontier.RudolphLagFinish
end
