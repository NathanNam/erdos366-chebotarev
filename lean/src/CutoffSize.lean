import NullPlan
import FlagSize

/-! The common tree has O(n) leaves even after reserving all 4 N Z
extension slots. The mass bound needs no upper endpoint of the mesh. -/
namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep Ortho Finset
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {x y : K}
  {n r t m j M k : ℕ} {B C T A H η : ℝ}

def treeCoeff (U N : ℕ) := (1+8*N)*(2*U+1)+2

theorem linear_tree (U N : ℕ) (hn : 0 < n) :
    ∃ r t : ℕ, 0 < r ∧ U*n ≤ copies r ∧ copies r ≤ (2*U+1)*n ∧
      4*N*copies r ≤ 2^t ∧ Fintype.card (Leaves r t) ≤ treeCoeff U N*n := by
  obtain ⟨r,t,hr,hlo,hhi,hcap,ht⟩ := sizes (U*n) N
  have hu : copies r ≤ (2*U+1)*n := by
    apply hhi.trans
    rw [add_mul,one_mul,mul_assoc]
    omega
  refine ⟨r,t,hr,hlo,hu,hcap,?_⟩
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  have h₁ : 2^t ≤ 2*(1+4*N*copies r) := ht.trans (by omega)
  calc
    _ ≤ (1+8*N)*copies r+2 := by linarith only [h₁]
    _ ≤ (1+8*N)*((2*U+1)*n)+2*n := Nat.add_le_add
      (Nat.mul_le_mul_left _ hu) (by omega)
    _ = _ := by unfold treeCoeff; ring

omit [IsGalois ℚ K] [Fintype P] in
theorem leaf_cap (a : Marks K P L) (i : P) (g : Aut K) (u : ℝ) :
    counts a i g u ≤ Fintype.card L := by
  calc
    _ ≤ ∑ _l : L, (1:ℕ) := by
      unfold counts
      apply sum_le_sum
      intro l _
      unfold indicator
      split <;> simp
    _ = _ := by simp

theorem leaf_mass (D : Inputs x y P S L n) {p q : ℕ}
    (hz : 1 ≤ D.mesh.z 0) (hp : Fintype.card P ≤ p*n) (hq : Fintype.card L ≤ q*n) :
    (∑ i, R (counts D.marked i)) ≤ (p:ℝ)*q * Module.finrank ℚ K * (n:ℝ)^2 := by
  apply D.size_mass hz (by positivity) (by exact_mod_cast hp)
  intro i g v _
  exact_mod_cast (leaf_cap D.marked i g (D.mesh.z v)).trans hq

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms linear_tree
#print axioms leaf_cap
#print axioms leaf_mass
