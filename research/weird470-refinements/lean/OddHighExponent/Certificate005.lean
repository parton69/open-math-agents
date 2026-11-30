import OddHighExponent.Certificate004

namespace OddHighExponent
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk40 : Certificate := (P (P (P (P (P (P (P (P (P (P D (E D (E (P D (E D D)) D))) D) D) (E (P (P (P (P (P D D) (E (J 69 D) (E (J 69 D) D))) (E (J 71 D) (E (J 73 D) D))) D) D) (E (P (P (P (P (P (P D D) D) (E (J 71 D) D)) (E (J 73 D) D)) D) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 73 D) (E (J 75 D) D))) D) D) (E (J 81 D) (E (J 83 D) D))) (E (J 85 D) (E (J 89 D) D))) D) D) (E (J 103 D) (E (J 107 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 75 D) D)) D) D) (E (J 85 D) D)) (E (J 89 D) D)) D) D) (E (J 107 D) D)) D) D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 77 D) (E (J 79 D) D))) (E (J 79 D) (E (J 81 D) D))) D) (E (J 85 D) (E (J 87 D) D))) D) D) (E (J 97 D) (E (J 101 D) D))) (E (J 103 D) (E (J 107 D) D))) D) D) (E (J 129 D) (E (J 135 D) D))) D) D) (E (J 185 D) (E (J 201 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 81 D) D)) (E (J 83 D) D)) D) (E (J 89 D) D)) D) D) (E (J 103 D) D)) (E (J 109 D) D)) D) D) (E (J 137 D) D)) D) D) (E (J 205 D) D)) D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 85 D) (E (J 87 D) D))) (E (J 87 D) (E (J 89 D) D))) D) (E (J 95 D) (E (J 97 D) D))) D) D) (E (J 109 D) (E (J 113 D) D))) (E (J 117 D) (E (J 121 D) D))) D) D) (E (J 149 D) (E (J 159 D) D))) D) D) (E (J 233 D) (E (J 259 D) D))) D) (E (J 425 D) (E (J 547 D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 81 D) D)) D) D) (E (J 89 D) D)) (E (J 93 D) D)) D) (E (J 101 D) D)) D) D) (E (J 117 D) D)) (E (J 125 D) D)) D) D) (E (J 165 D) D)) D) D) (E (J 269 D) D)) D) (E (J 563 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk40 : (State.search 539 684 41 3).Closed :=
  checkCertificate_sound cert_chunk40 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk41 : Certificate := (P (P (P (P (P (S (State.search 539 684 41 3) chunk40) D) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 93 D) (E (J 93 D) D))) D) (E (J 97 D) (E (J 99 D) D))) D) D) (E (J 109 D) (E (J 111 D) D))) (E (J 113 D) (E (J 115 D) D))) D) (E (J 125 D) (E (J 129 D) D))) D) D) (E (J 153 D) (E (J 159 D) D))) (E (J 167 D) (E (J 175 D) D))) D) D) (E (J 245 D) (E (J 267 D) D))) D) D) (E (J 581 D) (E (J 783 D) D))) D)) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 99 D) D)) D) (E (J 105 D) D)) D) D) (E (J 117 D) D)) (E (J 123 D) D)) D) (E (J 137 D) D)) D) D) (E (J 171 D) D)) (E (J 189 D) D)) D) D) (E (J 297 D) D)) D) D) (E (J 993 D) D)) D)) (E (J 43 D) D)))) D) D) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 117 D) (E (J 117 D) D))) (E (J 119 D) (E (J 119 D) D))) D) (E (J 125 D) (E (J 125 D) D))) (E (J 127 D) (E (J 129 D) D))) D) (E (J 135 D) (E (J 135 D) D))) D) D) D) (E (J 153 D) (E (J 155 D) D))) D) D) (E (J 175 D) (E (J 179 D) D))) D) (E (J 195 D) (E (J 201 D) D))) D) D) (E (J 245 D) (E (J 255 D) D))) (E (J 269 D) (E (J 285 D) D))) D) (E (J 347 D) (E (J 375 D) D))) D) D) (E (J 699 D) (E (J 857 D) D))) (E (J 1131 D) (E (J 1663 D) D))) D)) (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 127 D) D)) D) (E (J 131 D) D)) (E (J 135 D) D)) D) (E (J 141 D) D)) (E (J 145 D) D)) D) (E (J 155 D) D)) D) D) D) (E (J 181 D) D)) D) D) (E (J 211 D) D)) D) (E (J 243 D) D)) D) D) (E (J 325 D) D)) (E (J 371 D) D)) D) (E (J 535 D) D)) D) D) (E (J 2363 D) D))) (E (J 59 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk41 : (State.search 539 684 31 3).Closed :=
  checkCertificate_sound cert_chunk41 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk42 : Certificate := (P (P (P (P (S (State.search 539 684 31 3) chunk41) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 129 D) D)) D) D) D) D) D) D) (E (J 149 D) D)) D) (E (J 155 D) (E (J 157 D) D))) (E (J 159 D) (E (J 163 D) D))) D) (E (J 169 D) (E (J 173 D) D))) (E (J 175 D) (E (J 179 D) D))) D) (E (J 189 D) (E (J 193 D) D))) D) D) D) (E (J 229 D) (E (J 235 D) D))) D) D) (E (J 281 D) (E (J 293 D) D))) D) (E (J 337 D) (E (J 357 D) D))) D) D) (E (J 517 D) (E (J 571 D) D))) (E (J 643 D) (E (J 737 D) D))) D) (E (J 1383 D) (E (J 1985 D) D))) D)) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 141 D) D)) D) D) (E (J 147 D) D)) D) (E (J 153 D) D)) D) D) D) D) D) D) (E (J 179 D) D)) D) (E (J 189 D) D)) (E (J 197 D) D)) D) (E (J 211 D) D)) (E (J 219 D) D)) D) (E (J 241 D) D)) D) D) D) (E (J 311 D) D)) D) D) (E (J 413 D) D)) D) (E (J 551 D) D)) D) D) (E (J 1275 D) D)) (E (J 2479 D) D)) D)) (E (J 69 D) D)))) D) D) (E (J 143 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 297 D) D)) (E (J 301 D) D)) D) (E (J 305 D) D)) D) D) (E (J 313 D) D)) (E (J 315 D) D)) D) D) (E (J 323 D) D)) D) D) (E (J 333 D) D)) D) D) (E (J 343 D) D)) D) D) D) D) (E (J 365 D) D)) (E (J 369 D) D)) D) D) (E (J 385 D) D)) D) (E (J 395 D) D)) (E (J 401 D) D)) D) (E (J 415 D) D)) D) D) D) D) D) (E (J 465 D) D)) D) D) D) D) D) (E (J 535 D) D)) (E (J 549 D) D)) D) (E (J 583 D) D)) (E (J 603 D) D)) D) D) D) D) (E (J 729 D) D)) (E (J 763 D) D)) D) D) (E (J 895 D) D)) D) D) (E (J 1099 D) D)) D) (E (J 1309 D) D)) D) D) (E (J 1883 D) D)) D) D) (E (J 3579 D) D)) (E (J 5231 D) D)) D) D)) (E (J 195 (P (P (P (P (P (P D D) D) D) D) (E (J 17355 D) D)) (E (J 145843 D) D))) (E (J 199 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk42 : (State.search 539 684 23 3).Closed :=
  checkCertificate_sound cert_chunk42 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk43 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E D D)) (E (J 75 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) D) (E (J 83 D) D)) (E (J 85 D) D)) D) (E (J 91 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 87 D) D)) (E (J 89 D) D)) D) (E (J 97 D) D)) D) D) (E (J 113 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 89 D) D)) D) (E (J 93 D) D)) D) D) (E (J 103 D) D)) (E (J 109 D) D)) D) (E (J 119 D) D)) D) D) (E (J 143 D) D)) (E (J 155 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 103 D) D)) D) D) (E (J 113 D) D)) D) (E (J 121 D) D)) D) D) (E (J 137 D) D)) (E (J 145 D) D)) D) (E (J 165 D) D)) D) D) (E (J 217 D) D)) (E (J 247 D) D)) D) D) (E (J 465 D) (E (J 555 D) D))) D) D) (E (P (P (P (P D D) (E (J 587 D) D)) D) D) D))) D) (E (J 51 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 107 D) D)) (E (J 109 D) D)) D) (E (J 115 D) D)) D) D) D) (E (J 129 D) D)) D) D) (E (J 143 D) D)) D) (E (J 157 D) D)) D) D) (E (J 189 D) D)) (E (J 203 D) D)) D) (E (J 245 D) D)) D) D) (E (J 377 D) D)) (E (J 477 D) D)) D) D) (E (J 4741 D) D))) (E (J 53 (P (P (P D (E (J 637 D) D)) D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk43 : (State.search 5929 7581 43 3).Closed :=
  checkCertificate_sound cert_chunk43 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk44 : Certificate := (P (P (P (P (P (P (S (State.search 5929 7581 43 3) chunk43) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 115 D) D)) (E (J 117 D) D)) D) (E (J 123 D) D)) (E (J 125 D) D)) D) (E (J 133 D) D)) D) D) D) (E (J 151 D) D)) D) D) (E (J 171 D) D)) D) (E (J 191 D) D)) D) D) (E (J 239 D) D)) (E (J 263 D) D)) D) (E (J 335 D) D)) D) D) (E (J 651 D) D)) (E (J 1011 D) D)) D)) (E (J 57 (P (P D (E (J 1047 D) D)) (E (J 2455 D) D))) D))) D) (E (J 65 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 135 D) D)) D) D) D) D) D) D) (E (J 155 D) D)) D) (E (J 163 D) D)) (E (J 169 D) D)) D) (E (J 179 D) D)) (E (J 185 D) D)) D) (E (J 201 D) D)) D) D) D) (E (J 247 D) D)) D) D) (E (J 307 D) D)) D) (E (J 377 D) D)) D) D) (E (J 617 D) D)) (E (J 807 D) D)) D) (E (J 2443 D) D))) (E (J 67 D) D))) D) D) (E (J 97 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 201 D) D)) (E (J 203 D) D)) D) D) D) D) (E (J 215 D) D)) (E (J 219 D) D)) D) D) (E (J 227 D) D)) D) D) (E (J 239 D) D)) D) (E (J 247 D) D)) D) D) (E (J 263 D) D)) D) D) (E (J 281 D) D)) (E (J 289 D) D)) D) D) D) D) (E (J 335 D) D)) (E (J 347 D) D)) D) D) (E (J 393 D) D)) D) (E (J 435 D) D)) D) D) D) D) D) D) (E (J 749 D) D)) D) (E (J 989 D) D)) (E (J 1187 D) D)) D) (E (J 2075 D) D)) (E (J 3429 D) D)) D)) (E (J 107 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk44 : (State.search 5929 7581 31 3).Closed :=
  checkCertificate_sound cert_chunk44 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk45 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (P (P (P (P D D) (E (J 77 D) D)) (E (J 81 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 81 D) D)) D) D) (E (J 87 D) D)) (E (J 91 D) D)) D) (E (J 99 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 85 D) D)) D) D) (E (J 93 D) D)) (E (J 95 D) D)) D) (E (J 103 D) D)) D) D) (E (J 123 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 95 D) D)) D) (E (J 101 D) D)) D) D) (E (J 111 D) D)) (E (J 117 D) D)) D) (E (J 129 D) D)) D) D) (E (J 159 D) D)) (E (J 175 D) D)) D) D) D)) D) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 111 D) D)) D) D) (E (J 121 D) D)) D) (E (J 131 D) D)) D) D) (E (J 153 D) D)) (E (J 161 D) D)) D) (E (J 187 D) D)) D) D) (E (J 257 D) D)) (E (J 299 D) D)) D) D) (E (J 683 D) D)) D)) D)) D) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 141 D) D)) D) D) (E (J 159 D) D)) D) (E (J 177 D) D)) D) D) (E (J 217 D) D)) (E (J 235 D) D)) D) (E (J 293 D) D)) D) D) (E (J 509 D) D)) (E (J 707 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk45 : (State.search 65219 83448 43 3).Closed :=
  checkCertificate_sound cert_chunk45 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk46 : Certificate := (E (J 23 (P (P (P (S (State.search 5929 7581 31 3) chunk44) (E (J 123 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 259 D) D)) (E (J 261 D) D)) D) D) (E (J 269 D) D)) D) (E (J 275 D) D)) (E (J 277 D) D)) D) (E (J 283 D) D)) D) D) D) D) D) (E (J 305 D) D)) D) D) D) D) D) (E (J 335 D) D)) (E (J 341 D) D)) D) (E (J 353 D) D)) (E (J 361 D) D)) D) D) D) D) (E (J 403 D) D)) (E (J 413 D) D)) D) D) (E (J 449 D) D)) D) D) (E (J 495 D) D)) D) (E (J 533 D) D)) D) D) (E (J 609 D) D)) D) D) (E (J 719 D) D)) (E (J 767 D) D)) D) D) D) D) (E (J 1215 D) D)) (E (J 1391 D) D)) D) D) (E (J 2587 D) D)) D) (E (J 6765 D) D)) D)) (E (J 145 D) D))) D) D)) (E (J 23 (P (P (P (P (P (P (P (P (P (S (State.search 65219 83448 43 3) chunk45) (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 145 D) D)) D) D) D) (E (J 167 D) D)) D) D) (E (J 195 D) D)) D) (E (J 221 D) D)) D) D) (E (J 285 D) D)) (E (J 319 D) D)) D) (E (J 435 D) D)) D) D) (E (J 1175 D) D)) (E (J 3283 D) D))) D)) D) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 233 D) D)) D) D) D) (E (J 297 D) D)) D) D) (E (J 389 D) D)) D) (E (J 509 D) D)) D) D) (E (J 1069 D) D)) (E (J 1803 D) D)) D)) D)) D) D) (E (J 105 (P D (E (J 6323 D) D))) (E (J 117 D) D))) (E (J 135 D) (E (J 161 D) D))) D) D)) (E (J 23 (P (P (P (P (P (P (P (P (P D (E (J 57 D) D)) D) (E (J 67 D) D)) D) D) (E (J 105 D) D)) (E (J 137 D) D)) D) D)) (E (J 23 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk46 : (State.power 49 57 11 2 3).Closed :=
  checkCertificate_sound cert_chunk46 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk47 : Certificate := (E (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 41 D) (E (J 41 (P D (E D D))) D))) D) D) (E (P (P (P (P D D) (E (J 43 D) D)) D) D) D))) (E (P (P (P (P (P D D) (E (J 45 D) (E (J 47 D) D))) D) D) (E (J 59 D) (E (J 61 (P D D)) D))) (E (P (P (P (P (P (P D (E (J 43 D) D)) D) (E (J 47 D) D)) D) D) (E (J 63 D) D)) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 51 (P D (E D D))) (E (J 53 D) D))) D) (E (J 57 D) (E (J 59 D) D))) (E (J 61 (P D D)) (E (J 65 D) D))) D) (E (J 73 D) (E (J 79 D) D))) D) D) (E (J 119 D) (E (J 135 D) D))) (E (J 161 D) (E (J 197 D) D))) D) D) (E (J 25 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 57 D) D)) D) (E (J 65 D) D)) (E (J 69 D) D)) D) (E (J 85 D) D)) D) D) (E (J 153 D) D)) (E (J 227 D) D)) D)) (E (J 25 (P (P D (E (J 231 D) D)) D)) D)))) D) (E (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 45 D) D)) D) D) D)) (E (P (P (P (P (P (P D (E (J 45 D) D)) D) (E (J 51 D) D)) D) D) (E (J 69 D) D)) D)) D) D) (E (J 25 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 61 D) D)) D) (E (J 69 D) D)) (E (J 75 D) D)) D) (E (J 93 D) D)) D) D) (E (J 175 D) D)) (E (J 279 D) (E (J 413 D) D))) D)) (E (J 27 (P (P D (E (J 255 D) D)) (E (J 569 D) D))) D))) D) (E (P (P (P (P (P D (E (P D (E (J 69 D) D)) D)) D) D) (E (J 25 (P (P (P (P D D) (E (J 179 D) D)) (E (J 291 D) D)) D)) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk47 : (State.power 343 400 19 1 3).Closed :=
  checkCertificate_sound cert_chunk47 _ (by decide +kernel)

end OddHighExponent
