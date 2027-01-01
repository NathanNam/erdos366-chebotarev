import Y19Stable

namespace Erdos366.Bands
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep Erdos366.Layer
open Erdos366.Flag Erdos366.Diagonal
open scoped Classical
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {ι : Type} [Fintype ι] {m : ℕ}
    (τ : ι → Layer.Slot p E) (q : ι → ℕ) (P : ℕ) (a : ι → Fin m → 𝓞 E) (F : Coordinates p E m)

theorem at_zero (hb : Independent τ (fun i j => (a i j : E))) :
    signedCost τ q F (fun i j => (a i j : E)) 0 =
      volume τ q F (fun _ => 1) (fun i j => (a i j : E)) := by
  have hn : nu p 1 = 0 := by simpa using Erdos366.Cyclic.grid_power p 1 0
  have hf : (0 : Fin m → ℝ) = fun _ => nu p 1 := funext fun _ => hn.symm
  rw [hf]
  exact (signed_laws τ q F _ hb).1 (fun _ => 1) (fun _ => one_ne_zero)

/-- Extend the threshold in Spectral 8083–8089 to the real energies.
Approximate the cutoff slightly farther up than all the shifts. -/
theorem stable_real (hb : Independent τ (fun i j => (a i j : E))) (hP : 0 < P)
    (A : (Fin m → ℝ) → ℝ → ℝ) (hc : Continuous (Function.uncurry A))
    (ha : ∀ (u : Fin m → Tilt p) (z : Tilt p), (∀ j, u j ≠ 0) → z ≠ 0 →
      A (fun j => nu p (u j)) (nu p z) = finiteCost τ q P (rowsOver p a) F u z)
    (d : Fin m → ℝ) (x : ℝ) (hd : ∀ j, 0 ≤ d j) (hx : 0 ≤ x)
    (h0 : signedCost τ q F (fun i j => (a i j : E)) 0 + addCost τ q P ≤ x)
    (hlt : ∀ j, signedCost τ q F (fun i j => (a i j : E)) 0 + addCost τ q P + d j ≤ x) :
    A d x = signedCost τ q F (fun i j => (a i j : E)) d + addCost τ q P := by
  rw [at_zero τ q a F hb] at h0 hlt
  let b := fun i j => (a i j : E)
  have hr (i j) : Represents p (b i j) (rowsOver p a i j) :=
    ⟨1,a i j,by simp,by simp [b],by simp [rowsOver]⟩
  obtain ⟨hs,_,_,hsc,_⟩ := signed_laws τ q F b hb
  have hclosed : IsClosed {z : (Fin m → ℝ) × ℝ |
      A z.1 z.2 = signedCost τ q F b z.1 + addCost τ q P} :=
    isClosed_eq hc ((hsc.comp continuous_fst).add continuous_const)
  refine hclosed.closure_subset (a := (d,x)) ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  choose u hu using fun j => energy_dense p (d j + ε/4) (d j + ε/2)
    (by linarith [hd j]) (by linarith)
  obtain ⟨z,hz,hz'⟩ := energy_dense p (x + ε/2) (x + ε) (by linarith) (by linarith)
  refine ⟨(fun j => energy p (u j),energy p z),?_,?_⟩
  · change A (fun j => nu p (u j).val) (nu p z.val) =
      signedCost τ q F b (fun j => nu p (u j).val) + addCost τ q P
    rw [ha _ _ (fun j => (u j).property) z.property,
      hs (fun j => (u j).val) (fun j => (u j).property)]
    exact stable_at τ q P (rowsOver p a) F (fun j => (u j).val) z.val b hb hr hP
      (fun j => (u j).property) z.property (h0.trans (le_trans (by linarith : x ≤ x + ε/2) hz.le))
      (fun j => le_trans (show _ ≤ x + ε/2 from by
        change _ + energy p (u j) ≤ _
        exact le_trans (add_le_add_right (hu j).2.le _) (by rw [← add_assoc]; exact add_le_add_left (hlt j) _)) hz.le)
  · rw [Prod.dist_eq,max_lt_iff,dist_pi_lt_iff hε]
    constructor
    · intro j
      change dist (d j) (energy p (u j)) < ε
      rw [Real.dist_eq,abs_lt]
      constructor <;> linarith [(hu j).1,(hu j).2]
    · change dist x (energy p z) < ε
      rw [Real.dist_eq,abs_lt]
      constructor <;> linarith

end
end Erdos366.Bands
