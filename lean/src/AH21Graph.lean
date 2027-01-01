import AG21Axes

namespace Erdos366.GraphLift
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open scoped Classical
open Erdos366.Flag
open Erdos366.BlockFlag
variable {E ι : Type} [Field E] {m k r : ℕ} (π : Layout m k r)
  (q : ι → ℕ) (x : ι → Fin m → E) (b c : ι → Fin k → E)

def together (x : ι → Fin m → E) (b : ι → Fin k → E) (i : ι) :=
  BlockFlag.join π (x i) (b i)

def graphMap (T : (Fin k → E) →ₗ[E] (Fin m → E)) :
    (Fin k → E) →ₗ[E] (Fin r → E) where
  toFun v := BlockFlag.join π (T v) v
  map_add' v w := by
    funext j
    rcases cover_axes π j with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · simp only [Pi.add_apply,join_left,map_add]
    · simp only [Pi.add_apply,join_right]
  map_smul' a v := by
    funext j
    rcases cover_axes π j with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · simp only [Pi.smul_apply,join_left,map_smul,RingHom.id_apply]
    · simp only [Pi.smul_apply,join_right,RingHom.id_apply]

theorem graph_injective (T : (Fin k → E) →ₗ[E] (Fin m → E)) :
    Function.Injective (graphMap π T) := by
  intro v w h
  funext j
  have he : BlockFlag.join π (T v) v (right π j) = BlockFlag.join π (T w) w (right π j) :=
    congrFun h _
  rw [join_right,join_right] at he
  exact he

theorem graph_eq (T : (Fin k → E) →ₗ[E] (Fin m → E)) (h : ∀ i, T (b i) = x i) :
    graphMap π T ∘ b = together π x b := by
  funext i
  change BlockFlag.join π (T (b i)) (b i) = BlockFlag.join π (x i) (b i)
  rw [h]

end
end Erdos366.GraphLift
