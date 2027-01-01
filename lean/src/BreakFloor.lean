import BreakMesh

/-! All jumps of any single increasing affine floor on a compact interval
are among finitely many explicit points, including integer endpoints. -/
namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open GainLink.Packet Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4100000

variable {D : Mesh} {s t : Finset ℝ}

theorem Uncut.mono (hs : Uncut D s) (h : t ⊆ s) : Uncut D t :=
  fun m hm u hu x hx => hs m hm u hu x (h hx)

theorem Uncut.left (h : Uncut D (s ∪ t)) : Uncut D s :=
  h.mono (fun _ hx => mem_union.mpr (.inl hx))

theorem Uncut.right (h : Uncut D (s ∪ t)) : Uncut D t :=
  h.mono (fun _ hx => mem_union.mpr (.inr hx))

variable {X : ℝ} {m : ℕ} {u : ℝ}

theorem cell_bounds (h0 : D.z 0 = 1) (hX : D.z D.N = X)
    (hm : m < D.N) (hu : u ∈ Set.Ico (D.z m) (D.z (m+1))) :
    1 ≤ D.z m ∧ u < X := by
  have h : D.z 0 ≤ D.z m := D.increasing.monotoneOn
    (Nat.zero_le _) hm.le (Nat.zero_le _)
  have h' : D.z (m+1) ≤ D.z D.N := D.increasing.monotoneOn
    hm (show D.N ≤ D.N from le_rfl) hm
  exact ⟨h0.ge.trans h, hu.2.trans_le (h'.trans hX.le)⟩

def floorPoints (a b X : ℝ) : Finset ℝ :=
  (Icc ⌊a*1+b⌋ ⌊a*X+b⌋).image (fun k : ℤ => ((k:ℝ)-b)/a)

theorem cell_floor (h0 : D.z 0 = 1) (hX : D.z D.N = X)
    (hm : m < D.N) (hu : u ∈ Set.Ico (D.z m) (D.z (m+1)))
    {a b : ℝ} (ha : 0 < a) (h : Uncut D (floorPoints a b X)) :
    ⌊a*u+b⌋ = ⌊a*D.z m+b⌋ := by
  have hv := cell_bounds h0 hX hm hu
  have hmon : Monotone (fun t : ℝ => a*t+b) := fun _ _ h' =>
    add_le_add_left (mul_le_mul_of_nonneg_left h' ha.le) b
  apply le_antisymm _ (Int.floor_mono (hmon hu.1))
  let k := ⌊a*u+b⌋
  have hk : k ∈ Icc ⌊a*1+b⌋ ⌊a*X+b⌋ :=
    mem_Icc.mpr ⟨Int.floor_mono (hmon (hv.1.trans hu.1)),Int.floor_mono (hmon hv.2.le)⟩
  have hku : ((k:ℝ)-b)/a ≤ u := by
    rw [div_le_iff₀ ha, mul_comm u, sub_le_iff_le_add]
    exact Int.floor_le _
  have hkv := h m hm u hu _ (mem_image.mpr ⟨k,hk,rfl⟩) hku
  change ((k:ℝ)-b)/a ≤ D.z m at hkv
  rw [div_le_iff₀ ha, mul_comm (D.z m), sub_le_iff_le_add] at hkv
  exact Int.le_floor.mpr hkv

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail

#print axioms cell_floor
