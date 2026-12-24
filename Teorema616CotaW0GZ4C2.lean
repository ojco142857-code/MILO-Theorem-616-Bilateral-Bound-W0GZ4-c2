import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace CuadradosMagicos3x3.Nivel3

/-- Consecuencia bilateral en c = 2 con q central: F^4 < W y w0*gz^4*W < 167042*F^8 ⇒ w0*gz^4 < 167042*F^4.
    Teorema #616 del Índice Maestro de MILO (FORMAL_N3/AuditoriaSeccion8_13.lean, líneas 187-202). -/
theorem cota_w0gz4_por_F4_c2
    (F W w0 gz : ℤ)
    (hF : 0 < F)
    (hw0 : 0 < w0)
    (hgz : 0 < gz)
    (hF4W : F ^ 4 < W)
    (hWbound : w0 * gz ^ 4 * W < 167042 * F ^ 8) :
    w0 * gz ^ 4 < 167042 * F ^ 4 := by
  have hF4pos : 0 < F ^ 4 := by positivity
  have hwgz_pos : 0 < w0 * gz ^ 4 := by positivity
  have h1 : (w0 * gz ^ 4) * F ^ 4 < (w0 * gz ^ 4) * W := mul_lt_mul_of_pos_left hF4W hwgz_pos
  have h2 : F ^ 4 * (w0 * gz ^ 4) < F ^ 4 * (167042 * F ^ 4) := by
    have hr1 : F ^ 4 * (w0 * gz ^ 4) = (w0 * gz ^ 4) * F ^ 4 := by ring
    have hr2 : F ^ 4 * (167042 * F ^ 4) = 167042 * F ^ 8 := by ring
    linarith only [h1, hWbound, hr1, hr2]
  exact lt_of_mul_lt_mul_left h2 (le_of_lt hF4pos)

#print axioms cota_w0gz4_por_F4_c2

end CuadradosMagicos3x3.Nivel3
