import BP78Residues
import BP78Choice

namespace Erdos366.CollisionGate
open NumberField Matrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {E V : Type} [Field E] [NumberField E] [Fintype V] {p b r : ℕ} [Fact p.Prime]

def reduced (φ : V → 𝓞 E →+* ZMod p) (x : Fin b → 𝓞 E) (v : V) := φ v ∘ x

def onLetters (φ : V → 𝓞 E →+* ZMod p) (hr : r ≤ b)
    (M : Matrix (Fin b) (Fin b) (𝓞 E)) (x : Fin b → 𝓞 E) (v : V) :=
  first hr (φ v ∘ M.mulVec x)

def Realizes (φ : V → 𝓞 E →+* ZMod p) (A : ℕ)
    (g : V → Seed (ZMod p) b) (M : Matrix (Fin b) (Fin b) (𝓞 E)) :=
  (∀ v, M.map (φ v) = (g v).val) ∧
  (∀ i j, (A : 𝓞 E) ∣ M i j - (1 : Matrix (Fin b) (Fin b) (𝓞 E)) i j) ∧
  ∀ i j (σ : E →+* ℂ), ‖σ (M i j)‖ ≤ (((A*p)/2:ℕ):ℝ) * Erdos366.RingGate.mass σ

theorem lift_matrix (φ : V → 𝓞 E →+* ZMod p) (h : Separated φ)
    (A : ℕ) (hA : 0 < A) (co : Nat.Coprime A p) (g : V → Seed (ZMod p) b) :
    ∃ M, Realizes φ A g M := by
  choose m e d h using fun (i j : Fin b) => small_lift φ h (fun v => (g v).val i j) A hA co
    ((1 : Matrix (Fin b) (Fin b) (𝓞 E)) i j)
  exact ⟨Matrix.of m,fun v => Matrix.ext fun i j => e i j v,d,h⟩

omit [Fintype V] in
theorem read_lift {φ : V → 𝓞 E →+* ZMod p} {A : ℕ} {g : V → Seed (ZMod p) b}
    {M : Matrix (Fin b) (Fin b) (𝓞 E)} (lift : Realizes φ A g M)
    (hr : r ≤ b) (x : Fin b → 𝓞 E) :
    onLetters φ hr M x = project hr g (reduced φ x) := by
  funext v i
  change φ v (M.mulVec x (i.castLE hr)) = _
  rw [RingHom.map_mulVec,lift.1]
  rfl

end
end Erdos366.CollisionGate
