import P18Basis
import P18SepUnique

namespace Erdos366.Layer
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Global366 Global366.Jet

open OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
variable {ι : Type} {m : ℕ}
open Global366.SymStep
variable [IsGalois ℚ E] (τ : ι → Slot p E)
    (L : Col ((prism p).R E) m →ₗ[(prism p).R E] (ι → (prism p).R E))
variable [DecidableEq ι]

/-- The part of Spectral 6.18(a) that works for any finite list of
requests at a fixed base frequency. All lengths are in natural units. -/
structure Pivots : Prop where
  bases : ∀ k, KernelBases τ L k
  principal : ∀ k i, PrincipalRead (parameter τ) (direction τ) L k i
  attained : ∀ k i, IsLeast (valuesAt τ L k i) (sInf (valuesAt τ L k i))
  filtration : ∀ k, filtered τ L k (mass τ L k)
  contribution : ∀ k i (z : OC p), z ≠ 0 →
    (∀ a, a ∈ readings (parameter τ) (direction τ) L k i ↔ z ∣ a) →
    colength τ L (bump k i) = colength τ L k +
      (p.val:ℝ)^(-(τ i).1) * (-Real.log ‖(z : ℂ_[p])‖)
  sum : ∀ q (l : List ι), (∀ i, l.count i = q i) → colength τ L q = tally τ L 0 l

variable [Fintype ι]

theorem pivot_formula
    (h : ∀ k, Framed (parameter τ) L k)
    (hp : ∀ k i, PrincipalRead (parameter τ) (direction τ) L k i) :
    Pivots τ L where
  bases k := two_bases τ L k (h k)
  principal := hp
  attained k i := by
    obtain ⟨z,hz,he⟩ := hp k i
    have hh := least_value τ L k i z hz he
    rwa [hh.csInf_eq]
  filtration := measured_all τ L hp
  contribution := increment τ L hp
  sum := total τ L hp

open OAI.NumberTheory.Transcendence.Arith

/-- No separating vector, old basis, pivot, or minimum supplied by the caller.
The same lift works for every inverse coordinate change F and shift u. -/
theorem shifted_pivots (b : ι → Fin m → E) (hb : Independent τ b)
    (hint : ∀ i j, ∀ v : FinPlace E, v.resPrime.val = p.val → v.abv (b i j) ≤ 1) :
    ∃! a : ι → Fin m → (prism p).R E,
      (∀ i j, Represents p (b i j) (a i j)) ∧
      ∀ (F : Coordinates p E m) (u : Fin m → Tilt p), (∀ j, u j ≠ 0) →
        Pivots τ (corrected a F u) := by
  obtain ⟨a,ha,hu⟩ := row_lift p b hint
  refine ⟨a,⟨ha,?_⟩,fun c hc => hu c hc.1⟩
  intro F u h
  have all := local_frames τ b hb a ha F u h
  exact pivot_formula _ _ (fun k => (all k).1) (fun k i => ((all k).2 i).1)

end
end Erdos366.Layer
