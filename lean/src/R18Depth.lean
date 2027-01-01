import R18Shift
import R18Grid

namespace Erdos366.Flag
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep Erdos366.Layer
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
variable {ι : Type} {m : ℕ} [IsGalois ℚ E] (τ : ι → Layer.Slot p E) (q : ι → ℕ)

theorem at_colength (L : Col ((prism p).R E) m →ₗ[((prism p).R E)] (ι → ((prism p).R E)))
    (h : filtered τ L q (mass τ L q)) :
    ∃ w : Tilt p, w ≠ 0 ∧ nu p w = colength τ L q ∧
    ∀ y : Target (parameter τ) q, cutoff p ((prism p).R E) w • y ∈ LinearMap.range (requests (parameter τ) L q) := by
  let M := Coker (parameter τ) L q
  let _ : Module (prism p).A M := Module.compHom M (algebraMap (prism p).A ((prism p).R E))
  have a := annihilator p (M:=M) h
  obtain ⟨w,hw,he⟩ := a.1
  refine ⟨w,hw,he,?_⟩
  intro y
  let U := LinearMap.range (requests (parameter τ) L q)
  have hh : cutoff p ((prism p).R E) w • (U.mkQ y) = 0 := a.2 w hw he (U.mkQ y)
  rw [← map_smul] at hh
  exact (Submodule.Quotient.mk_eq_zero U).mp hh

omit [NumberField E] [IsGalois ℚ E] in
theorem scaled_cutoff (x y : Tilt p) :
    cutoff p ((prism p).R E) (x*y) = cutoff p ((prism p).R E) x * cutoff p ((prism p).R E) y := by
  have he := bracket_reduction p _ ((prism p).T.mul_mem (bracket_mem p x) (bracket_mem p y))
  rw [map_mul,reduction_bracket,reduction_bracket] at he
  unfold cutoff
  rw [he,map_mul]

theorem apply_taps (a : ι → Fin m → ((prism p).R E)) (F : Coordinates p E m)
    (u : Fin m → Tilt p) (hu : ∀ j, u j ≠ 0) (z : Tilt p) (hz : z ≠ 0)
    (hle : ∀ j, nu p (u j) ≤ nu p z)
    (y : Target (parameter τ) q)
    (h : y ∈ LinearMap.range (requests (parameter τ) (corrected a F (fun _ => 1)) q)) :
    cutoff p ((prism p).R E) z • y ∈ LinearMap.range (requests (parameter τ) (corrected a F u) q) := by
  obtain ⟨c,rfl⟩ := h
  have hd (j) : cutoff p ((prism p).R E) (u j) ∣ cutoff p ((prism p).R E) z :=
    map_dvd (algebraMap (prism p).A ((prism p).R E)) (cutoff_dvd p (hu j) hz (hle j))
  choose d hd' using hd
  let w := fun j => d j * c j
  have hw : taps (fun j => cutoff p ((prism p).R E) (u j)) w =
      taps (fun _ => cutoff p ((prism p).R E) z) c := by
    funext j
    change cutoff p ((prism p).R E) (u j) * (d j * c j) = cutoff p ((prism p).R E) z * c j
    rw [← mul_assoc,hd']
  refine ⟨w,?_⟩
  have ht : corrected a F (fun _ => z) c =
      cutoff p ((prism p).R E) z • corrected a F (fun _ => 1) c := by
    funext j
    rw [Pi.smul_apply,smul_eq_mul]
    simpa only [mul_one] using factor_taps a F (fun _ => 1) z c j
  have hy : corrected a F u w = corrected a F (fun _ => z) c := by
    simp only [corrected,Layer.shifted,LinearMap.comp_apply,hw]
  rw [requests,requests,LinearMap.comp_apply,LinearMap.comp_apply,hy,ht,map_smul]

/-- Source 7818–7825, written with a pointwise maximum bound, including
the empty input via a separate zero lower bound. -/
theorem depth [Fintype ι] [DecidableEq ι]
    (b : ι → Fin m → E) (hb : Independent τ b)
    (a : ι → Fin m → ((prism p).R E)) (ha : ∀ i k, Represents p (b i k) (a i k))
    (F : Coordinates p E m) (u : Fin m → Tilt p) (hu : ∀ j, u j ≠ 0)
    (x : Tilt p) (hx : x ≠ 0)
    (h0 : volume τ q F (fun _ => 1) b ≤ nu p x)
    (hxj : ∀ j, volume τ q F (fun _ => 1) b + nu p (u j) ≤ nu p x) :
    ∀ y : Target (parameter τ) q,
      cutoff p ((prism p).R E) x • y ∈ LinearMap.range (requests (parameter τ) (corrected a F u) q) := by
  let L := corrected a F (fun _ => 1)
  have h := local_frames τ b hb a ha F (fun _ => 1) (fun _ => one_ne_zero)
  have P : Pivots τ L := pivot_formula _ _ (fun k => (h k).1) (fun k j => ((h k).2 j).1)
  obtain ⟨w,hw,hwv,hwk⟩ := at_colength τ q L (P.filtration q)
  have hv := integral_volume τ q F (fun _ => 1) (fun _ => one_ne_zero) b hb a ha
  have he : nu p w = volume τ q F (fun _ => 1) b := hwv.trans hv.symm
  have mz : ∃ z : Tilt p, z ≠ 0 ∧ (∀ j, nu p (u j) ≤ nu p z) ∧ nu p z + nu p w ≤ nu p x := by
    cases isEmpty_or_nonempty (Fin m) with
    | inl h =>
      refine ⟨1,one_ne_zero,fun j => isEmptyElim j,?_⟩
      have hn : nu p 1 = 0 := by simpa using Erdos366.Cyclic.grid_power p 1 0
      rw [hn,zero_add,he]
      exact h0
    | inr h =>
      obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => nu p (u i)) Finset.univ_nonempty
      exact ⟨u j, hu j, fun i => hj i (Finset.mem_univ _),by rw [add_comm,he]; exact hxj j⟩
  obtain ⟨z,hz,hzu,hzx⟩ := mz
  have hadd : nu p (z*w) = nu p z + nu p w := energy_add p ⟨z,hz⟩ ⟨w,hw⟩
  have hd : cutoff p ((prism p).R E) (z*w) ∣ cutoff p ((prism p).R E) x :=
    map_dvd (algebraMap (prism p).A ((prism p).R E)) (cutoff_dvd p (mul_ne_zero hz hw) hx (hadd.le.trans hzx))
  obtain ⟨d,hd⟩ := hd
  intro y
  have eq : cutoff p ((prism p).R E) x • y =
      cutoff p ((prism p).R E) z • (cutoff p ((prism p).R E) w • (d • y)) := by
    rw [hd,scaled_cutoff]
    exact (mul_smul _ d y).trans (mul_smul _ _ (d • y))
  rw [eq]
  exact apply_taps τ q a F u hu z hz hzu _ (hwk _)

end
end Erdos366.Flag
