import OddValuation17.Certificate011

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk96 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 259 D) D)) (E (J 261 D) D)) D) D) (E (J 269 D) D)) D) (E (J 275 D) D)) (E (J 277 D) D)) D) (E (J 283 D) D)) D) D) D) D) D) (E (J 305 D) D)) D) D) D) D) D) (E (J 335 D) D)) (E (J 341 D) D)) D) (E (J 353 D) D)) (E (J 361 D) D)) D) D) D) D) (E (J 403 D) D)) (E (J 413 D) D)) D) D) (E (J 449 D) D)) D) D) (E (J 495 D) D)) D) (E (J 533 D) D)) D) D) (E (J 609 D) D)) D) D) (E (J 719 D) D)) (E (J 767 D) D)) D) D) D) D) (E (J 1215 D) D)) (E (J 1391 D) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk96 : (State.search 171941 227430 135 2).Closed :=
  checkCertificate_sound cert_chunk96 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk97 : Certificate := (P (P (P (P (S (State.search 5929 7581 37 3) chunk95) D) D) (E (J 97 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 201 D) D)) (E (J 203 D) D)) D) D) D) D) (E (J 215 D) D)) (E (J 219 D) D)) D) D) (E (J 227 D) D)) D) D) (E (J 239 D) D)) D) (E (J 247 D) D)) D) D) (E (J 263 D) D)) D) D) (E (J 281 D) D)) (E (J 289 D) D)) D) D) D) D) (E (J 335 D) D)) (E (J 347 D) D)) D) D) (E (J 393 D) D)) D) (E (J 435 D) D)) D) D) D) D) D) D) (E (J 749 D) D)) D) (E (J 989 D) D)) (E (J 1187 D) D)) D) (E (J 2075 D) D)) (E (J 3429 D) D)) D)) (E (J 107 (P D (E (J 263907 D) D))) (E (J 109 D) D)))) (E (J 123 (P (P (P (P (P (S (State.search 171941 227430 135 2) chunk96) D) (E (J 2587 D) D)) D) (E (J 6765 D) D)) D)) (E (J 145 D) (E (J 145 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk97 : (State.search 5929 7581 29 3).Closed :=
  checkCertificate_sound cert_chunk97 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk98 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (P (P (P (P D D) (E (J 77 D) D)) (E (J 81 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 81 D) D)) D) D) (E (J 87 D) D)) (E (J 91 D) D)) D) (E (J 99 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 85 D) D)) D) D) (E (J 93 D) D)) (E (J 95 D) D)) D) (E (J 103 D) D)) D) D) (E (J 123 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 95 D) D)) D) (E (J 101 D) D)) D) D) (E (J 111 D) D)) (E (J 117 D) D)) D) (E (J 129 D) D)) D) D) (E (J 159 D) D)) (E (J 175 D) D)) D) D) D)) D) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 101 D) D)) D) D) D) (E (J 111 D) D)) D) D) (E (J 121 D) D)) D) (E (J 131 D) D)) D) D) (E (J 153 D) D)) (E (J 161 D) D)) D) (E (J 187 D) D)) D) D) (E (J 257 D) D)) (E (J 299 D) D)) D) D) (E (J 683 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk98 : (State.search 65219 83448 47 3).Closed :=
  checkCertificate_sound cert_chunk98 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk99 : Certificate := (P (P (P (S (State.search 65219 83448 47 3) chunk98) D) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 111 D) D)) D) (E (J 117 D) D)) (E (J 119 D) D)) D) (E (J 125 D) D)) D) D) D) (E (J 141 D) D)) D) D) (E (J 159 D) D)) D) (E (J 177 D) D)) D) D) (E (J 217 D) D)) (E (J 235 D) D)) D) (E (J 293 D) D)) D) D) (E (J 509 D) D)) (E (J 707 D) D)) D) D)) D)) (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 119 D) D)) D) (E (J 125 D) D)) (E (J 127 D) D)) D) (E (J 133 D) D)) (E (J 137 D) D)) D) (E (J 145 D) D)) D) D) D) (E (J 167 D) D)) D) D) (E (J 195 D) D)) D) (E (J 221 D) D)) D) D) (E (J 285 D) D)) (E (J 319 D) D)) D) (E (J 435 D) D)) D) D) (E (J 1175 D) D)) (E (J 3283 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk99 : (State.search 65219 83448 41 3).Closed :=
  checkCertificate_sound cert_chunk99 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk100 : Certificate := (P (P (P (P (P (S (State.search 65219 83448 41 3) chunk99) D) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 143 D) D)) D) (E (J 149 D) D)) D) D) D) D) D) D) (E (J 175 D) D)) D) (E (J 185 D) D)) (E (J 191 D) D)) D) (E (J 205 D) D)) (E (J 213 D) D)) D) (E (J 233 D) D)) D) D) D) (E (J 297 D) D)) D) D) (E (J 389 D) D)) D) (E (J 509 D) D)) D) D) (E (J 1069 D) D)) (E (J 1803 D) D)) D)) (E (J 71 D) D))) D) D) (E (J 105 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 349 D) D)) (E (J 361 D) D)) D) D) D) D) (E (J 435 D) D)) (E (J 457 D) D)) D) D) (E (J 539 D) D)) D) (E (J 617 D) D)) D) D) D) D) D) D) (E (J 1539 D) D)) D) (E (J 3047 D) D)) (E (J 6323 D) D))) (E (J 117 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk100 : (State.search 65219 83448 31 3).Closed :=
  checkCertificate_sound cert_chunk100 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk101 : Certificate := (E (J 19 (P (P (P (P (P (P (P (P (P (P (P (S (State.search 539 684 43 3) chunk86) (S (State.power 539 684 41 1 2) chunk87)) D) (S (State.power 539 684 37 1 2) chunk88)) D) D) (S (State.power 539 684 31 1 2) chunk89)) (S (State.power 539 684 29 1 2) chunk90)) D) D) (S (State.power 539 684 23 1 2) chunk92)) D)) (E (J 23 (P (P (S (State.search 5929 7581 29 3) chunk97) D) D)) (E (J 23 (P (P (P (S (State.search 65219 83448 31 3) chunk100) (E (J 135 (P (P (P (P (P (P (P (P (P (P (P D (E (J 1043 D) D)) D) D) (E (J 1413 D) D)) (E (J 1615 D) D)) D) D) D) D) (E (J 7183 D) D)) (E (J 28633 D) D))) (E (J 161 D) D))) D) D)) (E (J 23 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) D) D) (E (J 49 (P (P (P (P (P D (E (J 303 D) D)) D) D) (E (J 713 D) D)) D)) D)) D) (E (J 53 (P (P (P (P D (E (J 527 D) D)) (E (J 739 D) D)) D) D)) D)) (E (J 57 (P (P D (E (J 1267 D) D)) (E (J 4123 D) D))) D)) D) (E (J 67 D) D)) D) D) (E (J 105 D) D)) (E (J 137 D) D)) D) D)) (E (J 23 (P (P (P D (E (J 137 D) D)) D) D)) (E (J 23 D) D))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk101 : (State.power 49 57 11 1 3).Closed :=
  checkCertificate_sound cert_chunk101 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk102 : Certificate := (P (P (P (P (P (P D D) (E (P (P (P D (E (J 41 D) (E (J 41 (P D (E D D))) D))) D) D) (E (P (P (P (P D D) (E (J 43 D) D)) D) D) D))) (E (P (P (P (P (P D D) (E (J 45 D) (E (J 47 D) D))) D) D) (E (J 59 D) (E (J 61 (P D D)) (E (J 63 D) D)))) (E (P (P (P (P (P (P D (E (J 43 D) D)) D) (E (J 47 D) D)) D) D) (E (J 63 D) (E (J 67 D) D))) (E (P (P (P D D) D) (E (J 63 D) D)) D)))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 51 (P D (E D D))) (E (J 53 D) D))) D) (E (J 57 D) (E (J 59 D) D))) (E (J 61 (P D D)) (E (J 65 D) D))) D) (E (J 73 D) (E (J 79 D) D))) D) D) (E (J 119 D) (E (J 135 D) (E (J 137 D) D)))) (E (J 161 D) (E (J 197 D) (E (J 199 D) D)))) D) D) (E (J 25 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 57 D) D)) D) (E (J 65 D) D)) (E (J 69 D) D)) D) (E (J 85 D) (E (J 91 D) D))) D) D) (E (J 153 D) (E (J 181 D) D))) (E (J 227 D) (E (J 309 D) D))) D)) (E (J 25 (P (P (P (P (P (P (P (P (P D (E (J 65 D) D)) (E (J 71 D) D)) D) (E (J 87 D) D)) D) D) (E (J 155 D) D)) (E (J 231 D) D)) D)) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk102 : (State.search 6517 8000 23 3).Closed :=
  checkCertificate_sound cert_chunk102 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk103 : Certificate := (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 45 D) D)) D) D) (E (P (P (P D (E (J 49 D) D)) D) D) D))) (E (P (P (P (P (P (P D (E (J 45 D) D)) D) (E (J 51 D) (E (J 53 D) D))) D) D) (E (J 69 D) (E (J 75 D) D))) (E (P (P (P (P (P D D) (E (J 55 D) D)) D) D) (E (J 75 D) D)) D))) D) D) (E (J 25 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 61 D) D)) D) (E (J 69 D) D)) (E (J 75 D) D)) D) (E (J 93 D) (E (J 99 D) D))) D) D) (E (J 175 D) (E (J 211 D) D))) (E (J 279 D) (E (J 413 D) D))) D)) (E (J 27 (P (P (P (P (P (P (P (P (P (P D (E (J 67 D) D)) D) (E (J 79 D) D)) (E (J 85 D) D)) D) (E (J 111 D) D)) D) D) (E (J 255 D) D)) (E (J 569 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk103 : (State.search 123823 152400 23 3).Closed :=
  checkCertificate_sound cert_chunk103 _ (by decide +kernel)

end OddValuation17
