import JetFamily
import L63End

namespace Erdos366.Layer
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Global366 Global366.Jet

variable {S A ι : Type} [CommRing S] [CommRing A] {m : ℕ}

abbrev Col (S : Type) (m : ℕ) := Fin m → S

def taps (t : Fin m → S) : Col S m →ₗ[S] Col S m :=
  LinearMap.pi fun j => (LinearMap.mulLeft S (t j)).comp (LinearMap.proj j)

def shifted (L : Col S m →ₗ[S] (ι → S)) (F : Col S m ≃ₗ[S] Col S m)
    (t : Fin m → S) := L.comp (F.toLinearMap.comp (taps t))

variable (ξ : ι → S) (θ : ι → S →+* A) (L : Col S m →ₗ[S] (ι → S))

def requests (k : ι → ℕ) := (reduceAt ξ k).comp L

def Witness (k : ι → ℕ) (i : ι) : Prop :=
  ∃ c : Col S m, ∃ z : S, requests ξ L k c = 0 ∧ L c i = ξ i ^ k i * z ∧ θ i z ≠ 0

def readings (k : ι → ℕ) (i : ι) : Set A :=
  {a | ∃ c : Col S m, ∃ z : S, requests ξ L k c = 0 ∧ L c i = ξ i ^ k i * z ∧ a = θ i z}

def Framed (k : ι → ℕ) : Prop :=
  ∃ B : Col S m →ₗ[S] Col S m, Function.Injective B ∧
    ∀ x, x ∈ LinearMap.range B ↔ requests ξ L k x = 0

theorem ready : Framed ξ L 0 := by
  refine ⟨LinearMap.id,fun _ _ h => h,fun x => iff_of_true ⟨x,rfl⟩ ?_⟩
  apply (reduce_zero_iff ξ 0 (L x)).mpr
  simp

theorem req_zero (k : ι → ℕ) (x : Col S m) :
    requests ξ L k x = 0 ↔ ∀ j, ξ j ^ k j ∣ L x j :=
  reduce_zero_iff ξ k (L x)

theorem divided {d : S} (hd : IsLeftRegular d) (f : Col S m →ₗ[S] S)
    (h : ∀ x, d ∣ f x) :
    ∃ g : Col S m →ₗ[S] S, ∀ x, f x = d * g x := by
  choose g hg using h
  refine ⟨⟨⟨g,?_⟩,?_⟩,hg⟩
  · intro x y
    apply hd
    dsimp only
    rw [← hg, mul_add, ← hg, ← hg, map_add]
  · intro a x
    change g (a • x) = a * g x
    apply hd
    dsimp only
    rw [← hg, mul_left_comm, ← hg, map_smul, smul_eq_mul]

end
end Erdos366.Layer
