import A57Source
namespace Erdos366.Sim
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Erdos366.Affine Erdos366.Chain Erdos366.Noise Erdos366.Edge
variable {κ n ι F E J : Type}

/-- Index the tail and all suffix-column positions by the existing noise keys. -/
def noiseKey (r : ℕ) (key : ℕ → n → ι) (k : n → ι) :
    n ⊕ (Fin r × n) → ι :=
  Sum.elim k (fun p => key p.1.val p.2)

variable [Fintype n] [DecidableEq n]
  (bs : List (Link ι n)) (e : n → ι)

/-- The phase labels can also index the *separate* family of noise variables.
Which label names a given suffix is arbitrary. Out of range the function
is still injective as required by the analytic input interface. -/
def nodeKey (j : ℕ) : n → ι :=
  if h : j < bs.length then (bs.get ⟨j,h⟩).e else e

theorem noiseKey_bijective (hb : Function.Bijective (label bs e)) :
    Function.Bijective (noiseKey bs.length (nodeKey bs e) e) := by
  have he : noiseKey bs.length (nodeKey bs e) e = label bs e := by
    funext p
    cases p with
    | inl i => rfl
    | inr q => simp [noiseKey,nodeKey,label]
  rw [he]
  exact hb

theorem tailKey_injective (hb : Function.Bijective (label bs e)) :
    Function.Injective e := by
  intro i j h
  exact Sum.inl.inj (hb.injective (a₁ := Sum.inl i) (a₂ := Sum.inl j) h)

theorem nodeKey_injective (hb : Function.Bijective (label bs e)) :
    ∀ j, Function.Injective (nodeKey bs e j) := by
  intro j
  unfold nodeKey
  split
  · rename_i hj
    intro i l h
    have he : (Sum.inr (⟨j,hj⟩,i) : n ⊕ (Fin bs.length × n)) =
        Sum.inr (⟨j,hj⟩,l) := hb.injective h
    exact congrArg Prod.snd (Sum.inr.inj he)
  exact tailKey_injective bs e hb

end
end Erdos366.Sim
