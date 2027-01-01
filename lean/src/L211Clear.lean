import L211Gap
import L211Budget
import L211Height

namespace Erdos366.Prices.LocalCost
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Erdos366.Prices.Interp Erdos366.Prices.Laws
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Erdos366.Prices.Torus
open Erdos366.Prices.Cut Erdos366.Prices.Approx NumberField
open OAI.NumberTheory.Transcendence.Arith.Gauge
open Erdos366.Prices.Other

variable {K X ν Y I : Type} [Field K] [NumberField K]
variable {n D a : ℕ} {t δ E F : ℝ}
variable {U : Finset (FinPlace K)} {P : Finset Nat.Primes}
variable {m : ℕ} {c : Place K → K}
variable {A : Type} [Field A] [CharZero A] [Fintype X]
variable {G : Functional circleWidth (trivAV A)} {L : Layout Plane X}
variable {H : Family ν A} {J : Family (Option ν) A} {i : K →+* A}
variable {s : Finset Plane} {w : ν → ℝ} {d : ν →₀ ℕ}
variable {T : X → MvPolynomial ν K}
variable {p : InfinitePlace K → Present K X ν}
variable {ρ : PairLaws A} {u : FinPlace ℚ} {q : LocalPair A u t}
variable {M r : ℝ}
variable {R : ∀ v : FinPlace ℚ, LocalPair A v t → Family ν A}
variable {S : Finset Nat.Primes}

variable {N : ℕ}

/-- The finite rational prime set is fixed before the tensor power. -/
def group (S P : Finset Nat.Primes) (a : ℕ) : Finset Nat.Primes :=
  (S ∪ (Finset.univ : Finset ↥a.primeFactors).image
    (fun x => (⟨x.val,(Nat.mem_primeFactors.mp x.property).1⟩ : Nat.Primes))) ∪ P

theorem contains (S P : Finset Nat.Primes) (a : ℕ) : S ⊆ group S P a :=
  fun _ hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx)

theorem divisors (ha : 0 < a) (S : Finset Nat.Primes)
    (hc : ChoiceAt U P a n m F E δ t c) :
    ∀ p : Nat.Primes, p.val ∣ a^n * m → p ∈ group S P a := by
  intro p hp
  rcases p.property.dvd_mul.mp hp with hx|hx
  · apply Finset.mem_union_left
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨⟨p.val,Nat.mem_primeFactors.mpr
      ⟨p.property,p.property.dvd_of_dvd_pow hx,ha.ne'⟩⟩,Finset.mem_univ _,rfl⟩
  exact Finset.mem_union_right _ (hc.2.1 p hx)

theorem where_group
    (hset : ∀ z : FinPlace K, z.resPrime ∈ S → z ∈ U)
    (hu : ∀ z : FinPlace K, z.resPrime.val ∣ a → z ∈ U)
    {j : Nat.Primes} (hj : j ∈ group S P a) (z : FinPlace K) (hz : z.resPrime = j)
    (M : ℝ) : z ∈ U ∨ z.resPrime ∈ P ∧ (if j ∈ S then M else 0) = 0 := by
  subst j
  by_cases h : z.resPrime ∈ S
  · exact Or.inl (hset z h)
  rcases Finset.mem_union.mp hj with hj|hj
  · have hx := (Finset.mem_union.mp hj).resolve_left h
    obtain ⟨p,_,he⟩ := Finset.mem_image.mp hx
    exact Or.inl (hu z (by rw [← he]; exact (Nat.mem_primeFactors.mp p.property).2.1))
  exact Or.inr ⟨hj,ite_eq_right h⟩

omit [NumberField K] in
theorem cleared (G : Functional circleWidth (trivAV A)) (i : K →+* A)
    (L : Layout Plane X) (W : X → K) (hw : W ≠ 0)
    (hn : 0 < N) (hnw : (N : K) • W ≠ 0)
    (hint : ∀ x, IsIntegral ℤ ((N : K) * W x)) (q : LocalPair A u t) :
    gap G (liftTest i ⟨X,inferInstance,L,(N:K) • W,hnw,hint⟩) q +
      t * Real.log (u.abv (N:ℚ)) = loss G i L W q := by
  let H := planar G (trivAV_ultra A)
  have hh : i ∘ ((N:K) • W) = (N:A) • (i ∘ W) := by
    funext x
    simp
  have hv : q.place (N:A) = u.abv (N:ℚ) := by simpa using q.over (N:ℚ)
  have hn' : (N:A) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hi := Cut.embed_ne i hw
  change H.real L (i ∘ ((N:K) • W)) - q.price.real L (i ∘ ((N:K) • W)) + _ =
    H.real L (i ∘ W) - q.price.real L (i ∘ W)
  rw [hh,real_smul _ L hn' hi,real_smul _ L hn' hi,trivAV_eq_one hn',
    Real.log_one,q.powered,Real.log_rpow (q.place.pos hn'),hv]
  ring

end
end Erdos366.Prices.LocalCost
