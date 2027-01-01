import FlagEnd

/-! Rules for factoring a normalized active matrix, over the complex
numbers at a single embedding. The blocks can be empty. -/
namespace Global366.SlotEnergy.Component.Volume
open Matrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

inductive Built : {I : Type} → [Fintype I] → Matrix I I ℂ → Prop
  | orthogonal {I : Type} [Fintype I] (A : Matrix I I ℂ)
      (h : A * Aᴴ = 1) : Built A
  | upper {I : Type} [Fintype I] [LinearOrder I] (A : Matrix I I ℂ)
      (ht : A.IsUpperTriangular) (hu : ∀ i, ‖A i i‖ = 1) : Built A
  | split {I J : Type} [Fintype I] [Fintype J] {A : Matrix I I ℂ} {B : Matrix J J ℂ}
      (ha : Built A) (hb : Built B) (C : Matrix J I ℂ) :
      Built (Matrix.fromBlocks A 0 C B)
  | reorder {I J : Type} [Fintype I] [Fintype J] {A : Matrix I I ℂ}
      (h : Built A) (e f : I ≃ J) : Built (A.reindex e f)
  | product {I : Type} [Fintype I] {A B : Matrix I I ℂ}
      (ha : Built A) (hb : Built B) : Built (A*B)
  | cancel {I : Type} [Fintype I] {A B : Matrix I I ℂ}
      (ha : Built A) (hab : Built (A*B)) : Built B

variable {I J : Type} [Fintype I] [Fintype J]

theorem det_change (d e : DecidableEq I) (A : Matrix I I ℂ) :
    @Matrix.det I d _ ℂ _ A = @Matrix.det I e _ ℂ _ A := by
  rw [Subsingleton.elim d e]

theorem Built.norm_det {A : Matrix I I ℂ} (h : Built A) : ‖A.det‖ = 1 := by
  induction h with
  | orthogonal A h =>
    have he := congrArg (fun M => ‖Matrix.det M‖) h
    simp only [det_mul,det_conjTranspose,norm_mul,norm_star,det_one,norm_one] at he
    nlinarith [norm_nonneg (A.det)]
  | @upper I inst ord A ht hu =>
    rw [det_change _ (inferInstanceAs (DecidableEq I)),det_of_isUpperTriangular ht,
      norm_prod,Finset.prod_eq_one (fun i _ => hu i)]
  | @split I J _ _ A B ha hb C ia ib =>
    rw [det_change _ (inferInstanceAs (DecidableEq (I ⊕ J)))]
    rw [det_fromBlocks_zero₁₂,norm_mul,ia,ib,one_mul]
  | reorder h e f ih =>
    rw [det_reindex,norm_mul,ih,mul_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (f.trans e.symm)) with h|h <;> simp [h]
  | product ha hb ia ib => rw [det_mul,norm_mul,ia,ib,one_mul]
  | cancel ha hab ia iab =>
    rw [det_mul,norm_mul,ia,one_mul] at iab
    exact iab

theorem Built.one : Built (1 : Matrix I I ℂ) :=
  .orthogonal _ (by simp)

theorem Built.shear (C : Matrix J I ℂ) :
    Built (fromBlocks 1 0 C 1) := .split .one .one C

/-- Changing active input basis by S separates two child blocks. C
is unrestricted: it can contain earlier scalar terms from active lifts. -/
theorem Built.refine {A : Matrix I I ℂ} {B : Matrix J J ℂ}
    {S X : Matrix (I ⊕ J) (I ⊕ J) ℂ} (hs : Built S)
    (ha : Built A) (hb : Built B) (C : Matrix J I ℂ)
    (he : S * X = fromBlocks A 0 C B) : Built X :=
  .cancel hs (by rw [he]; exact .split ha hb C)

end
end Global366.SlotEnergy.Component.Volume
#print axioms Global366.SlotEnergy.Component.Volume.Built.norm_det
#print axioms Global366.SlotEnergy.Component.Volume.Built.refine
