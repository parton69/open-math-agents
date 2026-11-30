import OddValuation17.Certificate088

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk712 : Certificate := (P (S (State.search 2233 2880 61 3) chunk711) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 131 D) D)) D) (E (J 137 D) D)) (E (J 139 D) D)) D) (E (J 147 D) D)) (E (J 151 D) D)) D) (E (J 161 D) D)) D) D) D) (E (J 189 D) D)) D) D) (E (J 223 D) (E (J 231 D) D))) D) (E (J 259 D) (E (J 271 D) D))) D) D) (E (J 353 D) (E (J 379 D) D))) (E (J 409 D) (E (J 445 D) D))) D) (E (J 619 D) (E (J 715 D) D))) D) D) (E (J 5877 D) D)) (E (J 61 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 169 D) D)) D) D) D) (E (J 201 D) D)) D) D) (E (J 239 D) D)) D) (E (J 279 D) D)) D) D) (E (J 393 D) D)) (E (J 463 D) D)) D) (E (J 749 D) D)) D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk712 : (State.search 2233 2880 59 3).Closed :=
  checkCertificate_sound cert_chunk712 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk713 : Certificate := (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 143 D) D)) D) (E (J 149 D) D)) D) D) D) D) D) D) (E (J 173 D) D)) D) (E (J 185 D) D)) (E (J 191 D) D)) D) (E (J 205 D) D)) (E (J 213 D) D)) D) (E (J 233 D) D)) D) D) D) (E (J 297 D) D)) D) D) (E (J 389 D) (E (J 411 D) D))) D) (E (J 507 D) (E (J 553 D) D))) D) D) (E (J 1063 D) (E (J 1325 D) D))) (E (J 1787 D) (E (J 2749 D) D))) D)) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 221 D) D)) (E (J 229 D) D)) D) (E (J 253 D) D)) D) D) D) (E (J 331 D) D)) D) D) (E (J 449 D) D)) D) (E (J 617 D) D)) D) D) (E (J 1693 D) D)) (E (J 4761 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk713 : (State.power 2233 2880 53 1 2).Closed :=
  checkCertificate_sound cert_chunk713 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk714 : Certificate := (E (J 81 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 165 D) D)) D) D) (E (J 171 D) D)) D) D) (E (J 179 D) D)) (E (J 181 D) D)) D) D) D) D) (E (J 199 D) D)) (E (J 203 D) D)) D) D) (E (J 217 D) D)) D) (E (J 229 D) D)) D) D) D) D) D) D) (E (J 295 D) D)) D) (E (J 327 D) D)) (E (J 347 D) D)) D) (E (J 395 D) D)) (E (J 429 D) D)) D) (E (J 519 D) D)) D) D) D) (E (J 989 D) (E (J 1127 D) D))) D) D) (E (J 4803 D) (E (J 15447 D) D)))) (E (J 83 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 341 D) D)) D) (E (J 383 D) D)) (E (J 409 D) D)) D) (E (J 481 D) D)) (E (J 529 D) D)) D) (E (J 673 D) D)) D) D) D) (E (J 1761 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk714 : (State.power 2233 2880 47 1 2).Closed :=
  checkCertificate_sound cert_chunk714 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk715 : Certificate := (E (J 97 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 197 D) D)) (E (J 199 D) D)) D) D) D) D) (E (J 211 D) D)) (E (J 213 D) D)) D) D) (E (J 223 D) D)) D) D) (E (J 233 D) D)) D) (E (J 241 D) D)) D) D) (E (J 255 D) D)) D) D) (E (J 273 D) D)) (E (J 281 D) D)) D) D) D) D) (E (J 325 D) D)) (E (J 335 D) D)) D) D) (E (J 377 D) D)) D) (E (J 415 D) D)) D) D) D) D) D) D) (E (J 695 D) D)) D) (E (J 895 D) D)) (E (J 1057 D) D)) D) (E (J 1705 D) D)) (E (J 2525 D) D)) D)) (E (J 101 (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 1099 D) D)) D) (E (J 1703 D) D)) (E (J 2395 D) D)) D) (E (J 17263 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk715 : (State.power 2233 2880 43 1 2).Closed :=
  checkCertificate_sound cert_chunk715 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk716 : Certificate := (E (J 107 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 227 D) D)) D) D) D) D) D) (E (J 241 D) D)) (E (J 245 D) D)) D) (E (J 251 D) D)) (E (J 255 D) D)) D) D) D) D) (E (J 275 D) D)) (E (J 279 D) D)) D) D) (E (J 295 D) D)) D) D) (E (J 315 D) D)) D) (E (J 331 D) D)) D) D) (E (J 357 D) D)) D) D) (E (J 393 D) D)) (E (J 407 D) D)) D) D) D) D) (E (J 507 D) D)) (E (J 535 D) D)) D) D) (E (J 651 D) D)) D) (E (J 771 D) D)) D) D) D) D) D) D) (E (J 3033 D) D)) D) (E (J 129471 D) D))) (E (J 115 (P (P (P (P (P D D) D) D) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk716 : (State.power 2233 2880 41 1 2).Closed :=
  checkCertificate_sound cert_chunk716 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk717 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 315 D) D)) D) D) D) D) (E (J 329 D) D)) (E (J 331 D) D)) D) (E (J 337 D) D)) D) D) (E (J 345 D) D)) (E (J 349 D) D)) D) D) (E (J 359 D) D)) D) D) (E (J 371 D) D)) D) D) (E (J 385 D) D)) D) D) D) D) (E (J 411 D) D)) (E (J 417 D) D)) D) D) (E (J 437 D) D)) D) (E (J 451 D) D)) (E (J 459 D) D)) D) (E (J 477 D) D)) D) D) D) D) D) (E (J 543 D) D)) D) D) D) D) D) (E (J 641 D) D)) (E (J 663 D) D)) D) (E (J 713 D) D)) (E (J 741 D) D)) D) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk717 : (State.search 82621 109440 185 2).Closed :=
  checkCertificate_sound cert_chunk717 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk718 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D D) D) D) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 101 D) D)) D) D) D) (E (J 111 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 103 D) D)) D) (E (J 107 D) D)) D) D) D) (E (J 119 D) D)) D) D) (E (J 133 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 109 D) D)) D) (E (J 113 D) D)) (E (J 115 D) D)) D) (E (J 121 D) D)) D) D) D) (E (J 137 D) D)) D) D) (E (J 153 D) D)) D) (E (J 169 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 111 D) D)) (E (J 113 D) D)) D) (E (J 117 D) D)) (E (J 121 D) D)) D) (E (J 127 D) D)) D) D) D) (E (J 143 D) D)) D) D) (E (J 163 D) D)) D) (E (J 181 D) D)) D) D) (E (J 221 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk718 : (State.search 64757 83616 71 3).Closed :=
  checkCertificate_sound cert_chunk718 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk719 : Certificate := (P (P (P (P (P (S (State.search 64757 83616 71 3) chunk718) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 117 D) D)) D) (E (J 123 D) D)) (E (J 125 D) D)) D) (E (J 131 D) D)) (E (J 135 D) D)) D) (E (J 141 D) D)) D) D) D) (E (J 163 D) D)) D) D) (E (J 189 D) D)) D) (E (J 213 D) D)) D) D) (E (J 273 D) D)) (E (J 303 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 141 D) D)) D) (E (J 149 D) D)) (E (J 153 D) D)) D) (E (J 161 D) D)) (E (J 167 D) D)) D) (E (J 179 D) D)) D) D) D) (E (J 215 D) D)) D) D) (E (J 259 D) D)) D) (E (J 307 D) D)) D) D) (E (J 449 D) D)) (E (J 543 D) D)) D) (E (J 987 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk719 : (State.search 64757 83616 61 3).Closed :=
  checkCertificate_sound cert_chunk719 _ (by decide +kernel)

end OddValuation17
