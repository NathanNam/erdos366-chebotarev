import PaceTrace

/-! Identify the computed output as the symmetric summand of the
prescribed graded space. This does not construct a Plan. -/
namespace Global366.SlotEnergy.Component.Interlace
open GainLink.Packet Module Submodule
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
variable {K T : Type} [Field K] [NumberField K] {n J : ℕ} {x y c d : K}

def pad (T : Type) (K : Type) [Field K] (n : ℕ) :
    (Fin (n+1) → K) →ₗ[K] (Coord n T → K) where
  toFun v := Sum.elim v (fun _ => 0)
  map_add' v w := by funext j; cases j <;> simp
  map_smul' a v := by funext j; cases j <;> simp

theorem pad_row (T : Type) (n : ℕ) (x y c d : K) (g : Aut K) (i : Fin (n+1)) :
    pad T K n ((mono n x y c d g).row i) =
      (monomials T n x y c d g).row (.inl i) := by
  funext j
  cases j <;> rfl

def result (hd : x*d-y*c=1) (order : Listing (Aut K)) (n J : ℕ)
    (inside : Aut K → Prop) (g : Aut K) (u : Freq) (k : ℕ) :=
  evolve (frames n hd) (profile inside) label (g,u) k
    (if k ≤ n*(Trace.cut 192 u.val).toNat then ⊤ else ⊥) (schedule order n J J)

theorem prescribed (hj : 0 < J) (he : Even n) (hd : x*d-y*c=1)
    (order : Listing (Aut K)) (inside : Aut K → Prop) (g : Aut K) (hg : inside g)
    (u : Freq) (k : ℕ) (f : T → Profile (Aut K)) {r : Option T → ℕ}
    (hr : Function.Injective r) :
    (result hd order n J inside g u k).map (pad T K n) =
      span K {v | ∃ i, k ≤ finalOrders f n g u.val i ∧ priorities n r i = r none ∧
        (monomials T n x y c d g).row i = v} := by
  unfold result
  rw [trace_end hj he hd order inside g hg u k,Submodule.map_span]
  apply congrArg (span K)
  ext v
  constructor
  · rintro ⟨_,⟨i,hi,rfl⟩,rfl⟩
    exact ⟨.inl i,hi,rfl,(pad_row _ _ _ _ _ _ _ _).symm⟩
  · rintro ⟨i,hi,hb,rfl⟩
    have h : block i = none := hr hb
    cases i with
    | inr t => cases h
    | inl j => exact ⟨_,⟨j,hi,rfl⟩,pad_row _ _ _ _ _ _ _ _⟩

open SymBlock

theorem last_result (hj : 0 < J) (he : Even n) (hd : x*d-y*c=1)
    (order : Listing (Aut K)) (inside : Aut K → Prop) (g : Aut K) (hg : inside g) :
    (result hd order n J inside g ⟨2,by norm_num⟩ (2*n)).map (pad Empty K n) =
        span K {lastRow Empty n x y c d g} := by
  let r : Option Empty → ℕ := fun _ => 0
  have hr : Function.Injective r := fun a b _ => Subsingleton.elim _ _
  let f : Empty → Profile (Aut K) := fun t => nomatch t
  rw [← peak_eq, prescribed hj he hd order inside g hg _ _ f hr]
  exact top_line hr x y c d g f n

theorem different (hj : 0 < J) (he : Even n) (hn : 0 < n) (hd : x*d-y*c=1)
    (order : Listing (Aut K)) (inside : Aut K → Prop) (g h : Aut K)
    (hg : inside g) (hh : inside h)
    (hne : g.symm x*h.symm y ≠ g.symm y*h.symm x) :
    ¬ result hd order n J inside g ⟨2,by norm_num⟩ (2*n) ≤
      result hd order n J inside h ⟨2,by norm_num⟩ (2*n) := by
  intro hle
  have hle' := Submodule.map_mono (f:=pad Empty K n) hle
  rw [last_result hj he hd order inside g hg,last_result hj he hd order inside h hh] at hle'
  exact hne (same_line Empty hn g h hle')

end
end Global366.SlotEnergy.Component.Interlace
open Global366.SlotEnergy.Component.Interlace
#print axioms prescribed
#print axioms different
