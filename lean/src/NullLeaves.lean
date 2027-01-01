import CoercMass

/-! Leaf shares from the scalar packet construction. A prescribed
indicator gets Z copies. The last share is itself a complete binary
tree for the additive extension. The tree is universal across rows. -/
namespace Global366.SlotEnergy.Component.Splice.Cross
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep Ortho Finset
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5100000
variable {n J : ℕ}
open Net
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {x y c d : K}
namespace Tail
variable {r k : ℕ}

def copies (r : ℕ) := 2^r - 1
abbrev Leaves (r k : ℕ) := Fin (copies r) ⊕ Fin (2^k)
def depth (r k : ℕ) : Leaves r k → ℕ := Sum.elim (fun _ => r) (fun _ => r+k)

theorem count_eq (r : ℕ) : copies r + 1 = 2^r := Nat.sub_add_cancel (by
  exact Nat.succ_le_of_lt (pow_pos (by decide) r))

theorem count_real (r : ℕ) : (copies r:ℝ) + 1 = 2^r := by exact_mod_cast count_eq r

theorem positive (hr : 0 < r) (l : Leaves r k) : 0 < depth r k l := by
  cases l <;> simp [depth] <;> omega

theorem kraft (r k : ℕ) : (∑ l : Leaves r k, ((2:ℝ)^depth r k l)⁻¹) = 1 := by
  rw [Fintype.sum_sum_type]
  simp only [depth,Sum.elim_inl,Sum.elim_inr,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add]
  rw [show (copies r:ℝ) = 2^r-1 by linarith only [count_real r]]
  field_simp
  ring

theorem capacity (r k : ℕ) (hr : 0 < r) : 2 ≤ Fintype.card (Leaves r k) := by
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  have h := count_eq r
  have hh : 2^1 ≤ (2:ℕ)^r := Nat.pow_le_pow_right (by decide) hr
  have hp : 0 < (2:ℕ)^k := by positivity
  omega

def marks (s : P → Aut K → ℝ → Prop) (b : Marks K P (Fin (2^k))) : Marks K P (Leaves r k) :=
  fun i => Sum.elim (fun _ => s i) (b i)

def bit (s : Aut K → ℝ → Prop) : Profile (Aut K) := fun g u => if s g u then 1 else 0
def combined (r : ℕ) (s b : Profile (Aut K)) : Profile (Aut K) :=
  fun g u => copies r * s g u + b g u

omit [IsGalois ℚ K] [Fintype P] in
theorem marked_count (s : P → Aut K → ℝ → Prop) (b : Marks K P (Fin (2^k))) (i : P) :
    counts (marks (r:=r) s b) i = combined r (bit (s i)) (counts b i) := by
  funext g u
  rw [counts,Fintype.sum_sum_type]
  change (∑ _ : Fin (copies r), bit (s i) g u) + counts b i g u = _
  simp only [combined,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

end Tail
end
end Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross
open Tail
#print axioms kraft
#print axioms marked_count
