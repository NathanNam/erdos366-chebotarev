import PaceEnd

/-! Physical maps in the V,W column order. To increase, the W block
has earlier priority even though the V columns still come first.
A change of V coordinates leaves all W coordinates fixed. -/
namespace Global366.SlotEnergy.Component.Splice
open Matrix SymStep GainLink.Packet Interlace
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

section
variable {I J K : Type} [Field K] [DecidableEq I] [DecidableEq J]

def liftBasis (J : Type) [DecidableEq J] (H : Matrix I I K) : Matrix (I ⊕ J) (I ⊕ J) K :=
  fromBlocks H 0 0 1

def exchange (up : Bool) (A : Matrix J I K) (B : Matrix I J K) : Matrix (I ⊕ J) (I ⊕ J) K :=
  if up then fromBlocks 1 0 A 1 else fromBlocks 1 (-B) 0 1

variable [Fintype I] [Fintype J]

theorem exchange_read (up : Bool) (A : Matrix J I K) (B : Matrix I J K)
    {H R : Matrix I I K} (hr : H * R = 1) :
    liftBasis J H * exchange up A B * liftBasis J R = exchange up (A * R) (H * B) := by
  cases up <;> simp [liftBasis,exchange,fromBlocks_multiply,hr]

theorem exchange_det (up : Bool) (A : Matrix J I K) (B : Matrix I J K) :
    (exchange up A B).det = 1 := by
  cases up
  · simp [exchange]
  · simp [exchange]

theorem liftBasis_det (J : Type) [Fintype J] [DecidableEq J] (H : Matrix I I K) :
    (liftBasis J H).det = H.det := by
  simp [liftBasis]
end

section
variable {I K : Type} [Field K] (s : I → Prop)

def pick (H : Matrix I I K) : Matrix {i // s i} I K := H.submatrix Subtype.val id
def place (R : Matrix I I K) : Matrix I {i // s i} K := R.submatrix id Subtype.val

variable [Fintype I] [DecidableEq I] {H R : Matrix I I K}

omit [DecidableEq I] in
theorem pick_mul (H R : Matrix I I K) : pick s H * R = pick s (H * R) := by
  ext i j
  rfl

omit [DecidableEq I] in
theorem mul_place (H R : Matrix I I K) : H * place s R = place s (H * R) := by
  ext i j
  rfl

theorem same_pick (hr : H * R = 1) (j : {i // s i}) (i : I) :
    (pick s H * R) j i = if i = j.val then 1 else 0 := by
  rw [pick_mul,hr]
  simp [pick,one_apply,eq_comm]

theorem same_place (hr : H * R = 1) (i : I) (j : {i // s i}) :
    (H * place s R) i j = if i = j.val then 1 else 0 := by
  rw [mul_place,hr]
  simp [place,one_apply]
end

section
variable {K : Type} [Field K] [NumberField K] {x y c d : K}

theorem mono_det (n : ℕ) (hd : x*d-y*c=1) (g : Aut K) :
    (mono n x y c d g).det = 1 := by
  have he : g.symm x * g.symm d - g.symm y * g.symm c = 1 := by
    rw [← map_mul,← map_mul,← map_sub,hd,map_one]
  rw [mono,powerMatrix_det,he,one_pow]

theorem mono_inv (n : ℕ) (hd : x*d-y*c=1) (g : Aut K) :
    mono n x y c d g * mono n d (-y) (-c) x g = 1 := by
  have he : g.symm x * g.symm d - g.symm y * g.symm c = 1 := by
    rw [← map_mul,← map_mul,← map_sub,hd,map_one]
  unfold mono
  rw [map_neg,map_neg,powerMatrix_mul]
  rw [show g.symm x * g.symm d + g.symm y * -g.symm c = 1 by linear_combination he,
      show g.symm x * -g.symm y + g.symm y * g.symm x = 0 by ring,
      show g.symm c * g.symm d + g.symm d * -g.symm c = 0 by ring,
      show g.symm c * -g.symm y + g.symm d * g.symm x = 1 by linear_combination he]
  ext i j
  simp [powerMatrix,entry_one,Matrix.one_apply,Fin.ext_iff]

theorem inv_mono (n : ℕ) (hd : x*d-y*c=1) (g : Aut K) :
    mono n d (-y) (-c) x g * mono n x y c d g = 1 := by
  simpa only [neg_neg] using
    mono_inv n (x:=d) (y:=-y) (c:=-c) (d:=x) (by linear_combination hd) g

theorem inverse_det (n : ℕ) (hd : x*d-y*c=1) (g : Aut K) :
    (mono n d (-y) (-c) x g).det = 1 :=
  mono_det n (by linear_combination hd) g

variable {n : ℕ} (s : Fin (n+1) → Prop) (up : Bool)

def physical (x y c d : K) (g : Aut K) :=
  exchange up (pick s (mono n x y c d g)) (place s (mono n d (-y) (-c) x g))

theorem physical_det (x y c d : K) (g : Aut K) : (physical s up x y c d g).det = 1 :=
  exchange_det _ _ _

theorem physical_read (hd : x*d-y*c=1) (g h : Aut K) :
    liftBasis {i // s i} (mono n x y c d h) * physical s up x y c d g *
        liftBasis {i // s i} (mono n d (-y) (-c) x h) =
      exchange up (pick s (mono n x y c d g) * mono n d (-y) (-c) x h)
        (mono n x y c d h * place s (mono n d (-y) (-c) x g)) :=
  exchange_read _ _ _ (mono_inv n hd h)

theorem physical_own (hd : x*d-y*c=1) (g : Aut K) :
    liftBasis {i // s i} (mono n x y c d g) * physical s up x y c d g *
        liftBasis {i // s i} (mono n d (-y) (-c) x g) =
      exchange up (Matrix.of fun j i => if i = j.val then 1 else 0)
        (Matrix.of fun i j => if i = j.val then 1 else 0) := by
  rw [physical_read s up hd g g]
  congr 1
  · ext j i
    exact same_pick s (mono_inv n hd g) j i
  · ext i j
    exact same_place s (mono_inv n hd g) i j
end

end
end Global366.SlotEnergy.Component.Splice
open Global366.SlotEnergy.Component.Splice
#print axioms exchange_read
#print axioms exchange_det
#print axioms liftBasis_det
#print axioms mono_det
#print axioms mono_inv
#print axioms inv_mono
#print axioms inverse_det
#print axioms physical_read
#print axioms physical_own
