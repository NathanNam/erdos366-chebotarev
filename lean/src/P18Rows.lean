import P18Slots
import P18SepLocal
import P18All

namespace Erdos366.Layer
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Global366 Global366.Jet

open OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
variable {ι : Type} {m : ℕ}

def rowMap {S : Type} [CommRing S] (a : ι → Fin m → S) : Col S m →ₗ[S] (ι → S) where
  toFun x i := ∑ j, a i j * x j
  map_add' x y := by ext i; simp [mul_add,Finset.sum_add_distrib]
  map_smul' s x := by
    funext i
    change (∑ j, a i j * (s * x j)) = s * ∑ j, a i j * x j
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm ..

abbrev Coordinates (p : Nat.Primes) (E : Type) [Field E] (m : ℕ) :=
  Col ((prism p).R E) m ≃ₗ[(prism p).R E] Col ((prism p).R E) m

def corrected (a : ι → Fin m → (prism p).R E) (F : Coordinates p E m)
    (u : Fin m → Tilt p) :=
  shifted (rowMap a) F (fun j => cutoff p ((prism p).R E) (u j))

variable (τ : ι → Slot p E) (b : ι → Fin m → E)

def Independent : Prop :=
  ∀ i, LinearIndependent E (fun j : {h // τ h = τ i} => b j.val)

variable [IsGalois ℚ E] [Fintype ι]

/-- Spectral 7771–7783. The choice of inverse basis change is arbitrary
over S. The denominator condition only involves the untransformed rows. -/
theorem local_witness (hb : Independent τ b)
    (a : ι → Fin m → (prism p).R E) (ha : ∀ i j, Represents p (b i j) (a i j))
    (F : Coordinates p E m) (u : Fin m → Tilt p) (hu : ∀ j, u j ≠ 0)
    (k : ι → ℕ) (i : ι) :
    Witness (parameter τ) (direction τ) (corrected a F u) k i := by
  apply witness_shift _ _ _ F _ k i (taps_ne τ u hu i)
  let I := {h // τ h = τ i}
  let ii : I := ⟨i,rfl⟩
  obtain ⟨v,hv,he⟩ := separate_local (fun j : I => b j.val) (hb i)
    (fun j : I => a j.val) (fun j => ha j.val) ii (τ i).1 (τ i).2
  refine ⟨v,hv,fun j hj hz => ?_⟩
  exact he ⟨j,same_slot τ i j hz⟩ (fun h => hj (congrArg Subtype.val h))

theorem local_frames [DecidableEq ι] (hb : Independent τ b)
    (a : ι → Fin m → (prism p).R E) (ha : ∀ i j, Represents p (b i j) (a i j))
    (F : Coordinates p E m) (u : Fin m → Tilt p) (hu : ∀ j, u j ≠ 0)
    (k : ι → ℕ) :
    Framed (parameter τ) (corrected a F u) k ∧ ∀ i,
      PrincipalRead (parameter τ) (direction τ) (corrected a F u) k i ∧
      Framed (parameter τ) (corrected a F u) (bump k i) := by
  let _ := ocValued p
  exact all_frames _ _ _ (regular τ) (vanishes τ) (onto τ)
    (local_witness τ b hb a ha F u hu) k

end
end Erdos366.Layer
