import FourColours.Main

/-! Prints the final theorem, the statement fixed before the proof, and the axioms used. -/

set_option pp.funBinderTypes true
set_option pp.numericTypes true

#check @FourColours.four_colours
#print FourColours.Statement
#check FourColours.statement
#print axioms FourColours.four_colours
#print axioms FourColours.statement
