import R18Cross
import R18Product

namespace Erdos366.Split
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep Erdos366.Layer Erdos366.Flag
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
variable {ι κ : Type} {m n : ℕ}
variable [IsGalois ℚ E] (τ : ι → Layer.Slot p E) (σ : κ → Layer.Slot p E)
    (q : ι → ℕ) (r : κ → ℕ)
    (F : Coordinates p E m) (G : Coordinates p E n)
    (u : Fin m → Tilt p) (v : Fin n → Tilt p)
    (a : ι → Fin m → ((prism p).R E)) (c : κ → Fin m → ((prism p).R E)) (b : κ → Fin n → ((prism p).R E))

/-- Subtract the off-diagonal image before solving for the second column.
The first block may have arbitrary rows in this image statement. -/
theorem image_split [Fintype κ] [DecidableEq κ]
    (hu : ∀ j, u j ≠ 0) (hv : ∀ j, v j ≠ 0)
    (d : κ → Fin n → E) (hd : Independent σ d)
    (hb : ∀ i k, Represents p (d i k) (b i k))
    (h0 : ∀ i, volume σ r G (fun _ => 1) d ≤ nu p (u i))
    (hgap : ∀ i j, volume σ r G (fun _ => 1) d + nu p (v j) ≤ nu p (u i))
    (z : Target (parameter (Sum.elim τ σ)) (Sum.elim q r)) :
    z ∈ LinearMap.range (requests (parameter (Sum.elim τ σ))
      (corrected (triangle a c b) (diagonal F G) (Fin.append u v)) (Sum.elim q r)) ↔
    (targetPair τ σ q r z).1 ∈ LinearMap.range (requests (parameter τ) (corrected a F u) q) ∧
    (targetPair τ σ q r z).2 ∈ LinearMap.range (requests (parameter σ) (corrected b G v) r) := by
  let U := LinearMap.range (requests (parameter σ) (corrected b G v) r)
  have hc := absorbed σ r c F u hu d hd b hb G v hv h0 hgap
  constructor
  · rintro ⟨w,rfl⟩
    obtain ⟨x,y,h⟩ : ∃ (x : Col ((prism p).R E) m) (y : Col ((prism p).R E) n), Fin.append x y = w :=
      ⟨upper w, lower w, halves w⟩
    rw [← h,request_pair]
    exact ⟨⟨x,rfl⟩,U.add_mem (hc x) ⟨y,rfl⟩⟩
  · rintro ⟨⟨x,hx⟩,hz⟩
    obtain ⟨y,hy⟩ := U.sub_mem hz (hc x)
    refine ⟨Fin.append x y,(targetPair τ σ q r).injective ?_⟩
    rw [request_pair,hx,hy,add_sub_cancel]

end
end Erdos366.Split
