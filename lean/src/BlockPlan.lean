import BlockLimit

/-! From the parallel comparison to a single Plan. The matching of
orders is a numerical condition. Compatibility across labels can be
tested just on the spans of the active prescribed heads. -/
namespace Global366.SlotEnergy.Component.SymBlock
open Chain Matrix GainLink.Packet
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {K : Type} [Field K] [NumberField K] {n t : ℕ} {up : Bool} {x y c d : K}
  {a : Positions n t up → Profile (Aut K)} {f : Residue n t up → Profile (Aut K)}
  {sel : Mask n} {g₀ : Aut K}

def Fits (sel : Mask n) (a : Positions n t up → Profile (Aut K))
    (f : Residue n t up → Profile (Aut K)) : Prop :=
  ∀ (g : Aut K) (u : ℝ), 0 < u → ∃ q : Orders n t,
    incoming up q = (fun i => a i g u) ∧ outgoing up sel q = finalOrders f n g u

def heads (x y c d : K) (g : Aut K) (o : Positions n t up → ℕ) (k b : ℕ) :=
  Submodule.span K {v | ∃ i, k ≤ o i ∧ priorities n (priority n t up) i = b ∧
    (frame n t up x y c d g).row i = v}

def Compatible (x y c d : K) (g₀ : Aut K) (f : Residue n t up → Profile (Aut K)) : Prop :=
  ∀ (g : Aut K) (u : ℝ), 0 < u → ∀ k, 0 < k → ∀ b,
    heads x y c d g₀ (finalOrders f n g u) k b = heads x y c d g (finalOrders f n g u) k b

theorem compatible_of_frame (f : Residue n t up → Profile (Aut K))
    (hf : ∀ g, frame n t up x y c d g = frame n t up x y c d g₀) :
    Compatible x y c d g₀ f := by
  intro g u _ k _ b
  unfold heads
  rw [hf g]

def makePlan (σ : K →+* ℂ) (hd : x*d-y*c=1) (fit : Fits sel a f)
    (hs : Compatible x y c d g₀ f) (r : Positions n t up → K) (hr : ∀ i, r i ≠ 0) :
    Plan x y n a f where
  old := (scaledRows sel x y c d g₀ r).row
  r := priority n t up
  unique := priority_inj n t up
  c := c
  d := d
  det := hd
  free g u hu k _ := by
    obtain ⟨q,hq,_⟩ := fit g u hu
    have h := (scaled_slot σ g₀ hd sel q r hr).1 k
    rw [hq] at h
    exact h
  grades g u hu := by
    obtain ⟨q,hq,ho⟩ := fit g u hu
    have h := (scaled_slot σ g₀ hd sel q r hr).2
    rw [hq,ho] at h
    intro k hk b
    exact (h k hk b).trans (hs g u hu k hk b)

end
end Global366.SlotEnergy.Component.SymBlock
open Global366.SlotEnergy.Component.SymBlock
#print axioms compatible_of_frame
#print axioms makePlan
