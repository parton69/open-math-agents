import OddValuation17.Certificate014

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk120 : Certificate := (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 99 D) D)) D) D) D) (E (J 109 D) D)) D) D) (E (J 121 D) (E (J 123 D) D))) D) (E (J 129 D) (E (J 133 D) D))) D) D) (E (J 149 D) (E (J 153 D) D))) (E (J 159 D) (E (J 163 D) D))) D) (E (J 183 D) (E (J 191 D) D))) D) D) (E (J 249 D) (E (J 267 D) D))) (E (J 289 D) (E (J 315 D) D))) D) D) (E (J 633 D) (E (J 815 D) D))) D) D)) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 103 D) D)) D) (E (J 107 D) D)) D) D) D) (E (J 119 D) D)) D) D) (E (J 131 D) D)) D) (E (J 143 D) D)) D) D) (E (J 167 D) D)) (E (J 179 D) D)) D) (E (J 211 D) D)) D) D) (E (J 303 D) D)) (E (J 363 D) D)) D) D) (E (J 1155 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk120 : (State.power 3773 4800 37 1 2).Closed :=
  checkCertificate_sound cert_chunk120 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk121 : Certificate := (E (J 65 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 135 D) D)) D) D) D) D) D) D) (E (J 157 D) D)) D) (E (J 165 D) D)) (E (J 169 D) D)) D) (E (J 181 D) D)) (E (J 187 D) D)) D) (E (J 203 D) D)) D) D) D) (E (J 249 D) (E (J 257 D) D))) D) D) (E (J 311 D) (E (J 325 D) D))) D) (E (J 383 D) (E (J 407 D) D))) D) D) (E (J 631 D) (E (J 715 D) D))) (E (J 831 D) (E (J 993 D) D))) D) (E (J 2681 D) (E (J 6521 D) D)))) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 157 D) D)) D) D) D) D) D) D) (E (J 185 D) D)) D) (E (J 197 D) D)) (E (J 205 D) D)) D) (E (J 221 D) D)) (E (J 231 D) D)) D) (E (J 255 D) D)) D) D) D) (E (J 333 D) D)) D) D) (E (J 453 D) D)) D) (E (J 623 D) D)) D) D) (E (J 1739 D) D)) (E (J 5151 D) D))) (E (J 69 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk121 : (State.power 3773 4800 31 1 2).Closed :=
  checkCertificate_sound cert_chunk121 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk122 : Certificate := (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 155 D) D)) (E (J 157 D) D)) D) D) D) D) (E (J 169 D) D)) (E (J 173 D) D)) D) D) (E (J 183 D) D)) D) (E (J 193 D) D)) D) D) D) D) D) D) (E (J 237 D) D)) D) (E (J 255 D) D)) (E (J 267 D) D)) D) (E (J 295 D) D)) (E (J 313 D) D)) D) (E (J 359 D) D)) D) D) D) (E (J 537 D) (E (J 575 D) D))) D) D) (E (J 943 D) (E (J 1091 D) D))) D) (E (J 2191 D) (E (J 3355 D) D))) D)) (E (J 83 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 233 D) D)) D) (E (J 247 D) D)) D) D) D) D) D) D) (E (J 325 D) D)) D) (E (J 363 D) D)) (E (J 387 D) D)) D) (E (J 449 D) D)) (E (J 491 D) D)) D) (E (J 613 D) D)) D) D) D) (E (J 1403 D) D)) D) D)) (E (J 83 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk122 : (State.power 3773 4800 29 1 2).Closed :=
  checkCertificate_sound cert_chunk122 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk123 : Certificate := (P (P (P (P (P (P (P (P (P (S (State.search 3773 4800 47 3) chunk118) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 87 D) (E (J 89 D) D))) D) D) (E (J 97 D) (E (J 97 D) D))) (E (J 99 D) (E (J 101 D) D))) D) (E (J 109 D) (E (J 111 D) D))) D) D) (E (J 129 D) (E (J 135 D) D))) (E (J 139 D) (E (J 145 D) D))) D) D) (E (J 189 D) (E (J 203 D) D))) D) D) (E (J 345 D) (E (J 407 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 87 D) D)) D) (E (J 91 D) D)) D) D) (E (J 101 D) D)) (E (J 105 D) D)) D) (E (J 115 D) D)) D) D) (E (J 139 D) D)) (E (J 151 D) D)) D) D) (E (J 211 D) D)) D) D) (E (J 423 D) D)) D) D))) (S (State.power 3773 4800 41 1 2) chunk119)) D) (S (State.power 3773 4800 37 1 2) chunk120)) D) D) (S (State.power 3773 4800 31 1 2) chunk121)) (S (State.power 3773 4800 29 1 2) chunk122))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk123 : (State.search 3773 4800 29 3).Closed :=
  checkCertificate_sound cert_chunk123 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk124 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 471 D) D)) D) (E (J 475 D) D)) D) D) (E (J 483 D) D)) (E (J 485 D) D)) D) D) D) D) (E (J 499 D) D)) (E (J 501 D) D)) D) D) D) D) (E (J 517 D) D)) D) D) D) (E (J 529 D) D)) D) (E (J 537 D) D)) D) D) D) (E (J 553 D) D)) D) D) (E (J 565 D) D)) D) (E (J 573 D) D)) D) D) (E (J 587 D) D)) D) D) (E (J 603 D) D)) D) D) D) (E (J 627 D) D)) D) D) (E (J 645 D) D)) D) (E (J 659 D) D)) (E (J 667 D) D)) D) D) D) D) (E (J 707 D) D)) D) D) (E (J 735 D) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk124 : (State.search 86779 115200 327 2).Closed :=
  checkCertificate_sound cert_chunk124 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk125 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (J 85 D) D)) D)) D) (E (P (P (P (P (P (P D (E (J 83 D) D)) D) D) (E (J 91 D) D)) (E (J 93 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 89 D) D)) D) (E (J 95 D) D)) D) D) (E (J 105 D) D)) (E (J 109 D) D)) D) (E (J 119 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 93 D) D)) D) (E (J 99 D) D)) D) D) (E (J 111 D) D)) (E (J 115 D) D)) D) (E (J 129 D) D)) D) D) (E (J 157 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 105 D) D)) D) D) (E (J 115 D) D)) D) (E (J 123 D) D)) D) D) (E (J 141 D) D)) (E (J 149 D) D)) D) (E (J 169 D) D)) D) D) (E (J 225 D) D)) (E (J 257 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk125 : (State.search 41503 53200 53 3).Closed :=
  checkCertificate_sound cert_chunk125 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk126 : Certificate := (P (P (P (P (P (S (State.search 41503 53200 53 3) chunk125) D) D) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 111 D) D)) D) (E (J 115 D) D)) (E (J 117 D) D)) D) (E (J 123 D) D)) D) D) D) (E (J 139 D) D)) D) D) (E (J 157 D) D)) D) (E (J 173 D) D)) D) D) (E (J 211 D) D)) (E (J 229 D) D)) D) (E (J 283 D) D)) D) D) (E (J 481 D) D)) (E (J 653 D) D)) D) D)) D)) D) (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 131 D) D)) D) (E (J 137 D) D)) (E (J 141 D) D)) D) (E (J 147 D) D)) (E (J 153 D) D)) D) (E (J 163 D) D)) D) D) D) (E (J 191 D) D)) D) D) (E (J 225 D) D)) D) (E (J 261 D) D)) D) D) (E (J 357 D) D)) (E (J 413 D) D)) D) (E (J 631 D) D)) D) D) (E (J 7175 D) D))) (E (J 61 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk126 : (State.search 41503 53200 43 3).Closed :=
  checkCertificate_sound cert_chunk126 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk127 : Certificate := (P (P (P (S (State.search 41503 53200 43 3) chunk126) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 133 D) D)) D) D) D) D) D) D) (E (J 153 D) D)) D) (E (J 161 D) D)) (E (J 167 D) D)) D) (E (J 177 D) D)) (E (J 183 D) D)) D) (E (J 199 D) D)) D) D) D) (E (J 243 D) D)) D) D) (E (J 301 D) D)) D) (E (J 369 D) D)) D) D) (E (J 593 D) D)) (E (J 765 D) D)) D) (E (J 2097 D) D)) D)) (E (J 67 D) D))) D) (E (J 77 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 163 D) D)) (E (J 165 D) D)) D) D) D) D) (E (J 179 D) D)) (E (J 183 D) D)) D) D) (E (J 195 D) D)) D) (E (J 205 D) D)) D) D) D) D) D) D) (E (J 255 D) D)) D) (E (J 279 D) D)) (E (J 293 D) D)) D) (E (J 327 D) D)) (E (J 349 D) D)) D) (E (J 405 D) D)) D) D) D) (E (J 645 D) D)) D) D) (E (J 1341 D) D)) D) (E (J 7023 D) D))) (E (J 81 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk127 : (State.search 41503 53200 37 3).Closed :=
  checkCertificate_sound cert_chunk127 _ (by decide +kernel)

end OddValuation17
