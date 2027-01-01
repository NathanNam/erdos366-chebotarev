import BlockBasis
import BlockMap
import BlockPlaces

/-! One fixed label, all its archimedean embeddings, all cut orders.
Read back in the inverse monomial basis before taking any cut. -/
namespace Global366.SlotEnergy.Component.SymBlock
open Chain Matrix GainLink GainLink.Packet Filter
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {K : Type} [Field K] [NumberField K] {n t : ℕ} {up : Bool} {x y c d : K}

def price (n t : ℕ) (up : Bool) (x y : K) (g : Aut K) (τ : K →ₐ[ℚ] ℂ) :
    Positions n t up → ℝ :=
  Sum.elim (fun i => gs n (archLog (g.symm x) (g.symm y) τ) i.val) (fun _ => 0)

def idealRows (t : ℕ) (up : Bool) (sel : Mask n) (x y c d : K) (g : Aut K)
    (τ : K →ₐ[ℚ] ℂ) :=
  scaled τ.toRingHom (system K n t up sel) (frame n t up x y c d g) (price n t up x y g τ)

def normalize (x y c d : K) (g : Aut K) (τ : K →ₐ[ℚ] ℂ)
    (X : Matrix (Positions n t up) (Positions n t up) ℂ) :=
  X * (frame n t up d (-y) (-c) x g).map τ.toRingHom *
    diagonal (fun i => (Real.exp (price n t up x y g τ i) : ℂ))

theorem read_limit (t : ℕ) (up : Bool) (sel : Mask n) (g : Aut K)
    (hd : x*d-y*c=1) (τ : K →ₐ[ℚ] ℂ) :
    normalize x y c d g τ (idealRows t up sel x y c d g τ) = system ℂ n t up sel :=
  (unscale τ.toRingHom _ _ _ (frame_inv n t up g hd) _).trans
    (map_system τ.toRingHom n t up sel)

theorem approx_frame (t : ℕ) (up : Bool) (sel : Mask n) (x y c d : K) (g : Aut K) :
    ∃ r : ℕ → Positions n t up → K, (∀ l i, r l i ≠ 0) ∧
      ∀ (τ : K →ₐ[ℚ] ℂ) i j,
        Tendsto (fun l => τ (scaledRows sel x y c d g (r l) i j)) atTop
          (𝓝 (idealRows t up sel x y c d g τ i j)) := by
  let p : NumberField.InfinitePlace K → Positions n t up → ℝ := fun v =>
    Sum.elim (fun i => gs n (placeLog (g.symm x) (g.symm y) v) i.val) (fun _ => 0)
  obtain ⟨r,hr,h⟩ := approx_places (system K n t up sel) (frame n t up x y c d g) p
  refine ⟨r,hr,fun τ i j => ?_⟩
  have hl := h τ i j
  simp only [p,placeLog_eq] at hl
  exact hl

theorem realized (up : Bool) (sel : Mask n) (g : Aut K) (hd : x*d-y*c=1)
    (τ : K →ₐ[ℚ] ℂ) (q : Orders n t) :
    letI : LinearOrder (Positions n t up) := positionOrder n t up
    Realized (normalize x y c d g τ (idealRows t up sel x y c d g τ))
      (incoming up q) (outgoing up sel q) := by
  let _ : LinearOrder (Positions n t up) := positionOrder n t up
  obtain ⟨A,_⟩ := tied (RingHom.id ℂ) up sel q
  rw [read_limit t up sel g hd]
  exact ⟨_,fun _ _ _ _ => rfl,⟨A⟩⟩

end
end Global366.SlotEnergy.Component.SymBlock
open Global366.SlotEnergy.Component.SymBlock
#print axioms read_limit
#print axioms approx_frame
#print axioms realized
