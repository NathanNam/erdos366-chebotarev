import V19Frame
import V19Ideal

namespace Erdos366.FiniteImage
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer

variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {ι : Type} {m : ℕ} (τ : ι → Layer.Slot p E) (q : ι → ℕ)
    (P : ℕ) (a : ι → Fin m → (prism p).R E) (x : Tilt p) (L : ℕ)

section
variable {S : Type} [CommRing S] (z : S) (ξ : ι → S) (k : ι → ℕ)
    (c : S)

theorem annihilation (h : ∀ y : Target ξ k ⧸ multiples (Target ξ k) z, c • y = 0) :
    ∀ i, c ∈ pair z (ξ i ^ k i) := by
  let π := (multiples (Target ξ k) z).mkQ
  let v : ι → S := fun _ => 1
  have hh := h (π (reduceAt ξ k v))
  rw [← map_smul,← map_smul] at hh
  have ht := (reduce_pair z ξ k (c • v)).mp hh
  simpa only [Pi.smul_apply,smul_eq_mul,v,mul_one] using ht

theorem slice_ker (P : ℕ) (b : ι → Fin m → S) (y : Col S m) :
    slice (requests ξ (rowMap b) k) P z y = 0 ↔
      ∀ i, (P:S) * rowMap b y i ∈ pair z (ξ i ^ k i) := by
  let π := (multiples (Target ξ k) z).mkQ
  change π ((P:S) • reduceAt ξ k (rowMap b y)) = 0 ↔ _
  rw [← map_smul]
  exact reduce_pair z ξ k _

theorem drop_row (P : ℕ) (b : ι → Fin m → S) (y : Col S m) (i : ι) :
    let π := Ideal.Quotient.mk (pair c z)
    π ((P:S) * rowMap b y i) =
      (P:S ⧸ pair c z) * rowMap (fun l j => π (b l j)) (drop c z y) i := by
  intro π
  change π ((P:S) * ∑ j, b i j * y j) =
    (P:S ⧸ pair c z) * ∑ j, π (b i j) * π (y j)
  rw [map_mul,map_natCast,map_sum]
  simp only [map_mul]

end

/-- Spectral 8044–8052. The kernel imposes exactly the individual
divisibilities on columns in the truncated ring. -/
theorem row_kernel (hx : x ≠ 0) (hL : enough τ q x L)
    (ψ : readingType (m:=m) τ q x L) (hψ : reads τ q P a x L ψ)
    (y : cols p E x L m) :
    let π := Ideal.Quotient.mk (pair ((p.val:(prism p).R E)^L) (cutoff p ((prism p).R E) x))
    y ∈ LinearMap.ker ψ ↔ ∀ i, π (parameter τ i) ^ q i ∣
      (P:frameRing p ((prism p).R E) x L) * rowMap (fun l j => π (a l j)) y i := by
  let z := cutoff p ((prism p).R E) x
  let c := (p.val:(prism p).R E)^L
  have ha := annihilation z (parameter τ) q c (target_killed τ q x hx L hL)
  obtain ⟨w,rfl⟩ := drop_surj c z y
  intro π
  rw [LinearMap.mem_ker,hψ]
  refine (slice_ker z (parameter τ) q P a w).trans ?_
  apply forall_congr'
  intro i
  rw [modulo_pair c z _ _ (ha i),map_pow,drop_row]

end
end Erdos366.FiniteImage
