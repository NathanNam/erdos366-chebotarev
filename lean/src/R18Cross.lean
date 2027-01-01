import R18Depth
import R18Requests

namespace Erdos366.Split
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep Erdos366.Layer Erdos366.Flag
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
variable {ι κ : Type} {m n : ℕ}

variable [IsGalois ℚ E] (σ : κ → Layer.Slot p E) (r : κ → ℕ)
    (c : κ → Fin m → ((prism p).R E)) (F : Coordinates p E m) (u : Fin m → Tilt p)

theorem cross_divisible (hu : ∀ j, u j ≠ 0) (z : Tilt p) (hz : z ≠ 0)
    (hle : ∀ i, nu p z ≤ nu p (u i)) (x : Col ((prism p).R E) m) :
    ∃ w : Target (parameter σ) r,
      requests (parameter σ) (corrected c F u) r x = cutoff p ((prism p).R E) z • w := by
  have hd (i) : cutoff p ((prism p).R E) z ∣ cutoff p ((prism p).R E) (u i) :=
    map_dvd (algebraMap (prism p).A ((prism p).R E)) (cutoff_dvd p hz (hu i) (hle i))
  choose d hd' using hd
  let y := fun i => d i * x i
  have ht : taps (fun i => cutoff p ((prism p).R E) (u i)) x = cutoff p ((prism p).R E) z • y := by
    funext i
    change cutoff p ((prism p).R E) (u i) * x i = cutoff p ((prism p).R E) z * (d i * x i)
    rw [hd', mul_assoc]
  refine ⟨reduceAt (parameter σ) r (rowMap c (F y)),?_⟩
  simp only [requests,corrected,Layer.shifted,LinearMap.comp_apply,LinearEquiv.coe_coe,ht,map_smul]

/-- No invertibility or other condition on the cross rows is needed.
The common depth estimate uses only the lower diagonal restrictions. -/
theorem absorbed [Fintype κ] [DecidableEq κ] (hu : ∀ j, u j ≠ 0)
    (d : κ → Fin n → E) (hd : Independent σ d)
    (b : κ → Fin n → ((prism p).R E)) (hb : ∀ i k, Represents p (d i k) (b i k))
    (G : Coordinates p E n) (v : Fin n → Tilt p) (hv : ∀ k, v k ≠ 0)
    (h0 : ∀ i, volume σ r G (fun _ => 1) d ≤ nu p (u i))
    (hgap : ∀ i j, volume σ r G (fun _ => 1) d + nu p (v j) ≤ nu p (u i))
    (x : Col ((prism p).R E) m) :
    requests (parameter σ) (corrected c F u) r x ∈
      LinearMap.range (requests (parameter σ) (corrected b G v) r) := by
  cases isEmpty_or_nonempty (Fin m) with
  | inl hs =>
    rw [show x = 0 from Subsingleton.elim ..,map_zero]
    exact Submodule.zero_mem _
  | inr hs =>
    obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (fun j => nu p (u j))
      Finset.univ_nonempty
    obtain ⟨w,hw⟩ := cross_divisible σ r c F u hu (u i) (hu i) (fun k => hi k (Finset.mem_univ _)) x
    rw [hw]
    exact depth σ r d hd b hb G v hv (u i) (hu i) (h0 i) (hgap i) w

end
end Erdos366.Split
