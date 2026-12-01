import OddValuation17.Certificate136

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1096 : Certificate := (P (P (P (P (P (P (P (P (P (P (S (State.search 85 108 67 4) chunk1083) D) D) (E (P (P (P (P (S (State.search 5185 6696 71 3) chunk1084) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 119 D) D)) D) (E (J 125 D) D)) (E (J 127 D) D)) D) (E (J 133 D) D)) (E (J 137 D) D)) D) (E (J 145 D) D)) D) D) D) (E (J 167 D) D)) D) D) (E (J 193 D) D)) D) (E (J 219 D) D)) D) D) (E (J 283 D) D)) (E (J 317 D) D)) D) D)) D) D) (E (P (P (P D (E (P D D) D)) D) D) D))) (E (S (State.search 5015 6480 61 3) chunk1086) (E (P (P (P (P (P D D) (E (P (P D (E (J 433 D) D)) D) D)) D) D) (E (J 65 (P (P (P (P D (E (J 801 D) D)) (E (J 1155 D) D)) D) (E (J 27071 D) D))) D)) D))) D) D) (S (State.power 85 108 53 1 3) chunk1090)) D) D) (E (P (P (P (P (P (S (State.search 3995 5184 59 3) chunk1094) D) D) (E (J 117 (P (S (State.search 211735 279936 121 2) chunk1095) D)) (E (J 121 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 75 (P (P (P D D) (E (J 1919 D) D)) D)) D)) (E (J 77 (P (P D D) (E (J 7117 D) D))) D)) D) (E (J 83 D) D)) D) D) (E (J 95 D) D)) (E (J 99 D) D)) D) D) (E (J 123 D) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1096 : (State.search 85 108 47 4).Closed :=
  checkCertificate_sound cert_chunk1096 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1097 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) D) D) D) D)) D) (E (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 137 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 141 D) D)) D) (E (J 147 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 129 D) D)) D) D) D) D) D) D) (E (J 147 D) D)) D) (E (J 155 D) D)) (E (J 159 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 133 D) D)) D) D) D) D) D) D) (E (J 153 D) D)) D) (E (J 161 D) D)) (E (J 165 D) D)) D) (E (J 175 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 135 D) D)) D) (E (J 141 D) D)) D) D) D) D) D) D) (E (J 163 D) D)) D) (E (J 171 D) D)) (E (J 177 D) D)) D) (E (J 189 D) D)) (E (J 195 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1097 : (State.search 3655 4752 97 3).Closed :=
  checkCertificate_sound cert_chunk1097 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1098 : Certificate := (P (P (P (P (P (P (P (S (State.search 3655 4752 97 3) chunk1097) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 145 D) D)) (E (J 147 D) D)) D) D) (E (J 155 D) D)) D) (E (J 161 D) D)) D) D) D) D) D) D) (E (J 191 D) D)) D) (E (J 203 D) D)) (E (J 211 D) D)) D) (E (J 227 D) D)) (E (J 239 D) D)) D) (E (J 263 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 153 D) D)) D) D) D) D) (E (J 165 D) D)) (E (J 167 D) D)) D) D) (E (J 177 D) D)) D) (E (J 185 D) D)) D) D) D) D) D) D) (E (J 225 D) D)) D) (E (J 243 D) D)) (E (J 253 D) D)) D) (E (J 279 D) D)) (E (J 295 D) D)) D) (E (J 335 D) D)) D) D) D) (E (J 485 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1098 : (State.search 3655 4752 83 3).Closed :=
  checkCertificate_sound cert_chunk1098 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1099 : Certificate := (P (P (P (P (P (S (State.search 3655 4752 83 3) chunk1098) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 159 D) D)) D) D) (E (J 165 D) D)) (E (J 167 D) D)) D) D) D) D) (E (J 183 D) D)) (E (J 187 D) D)) D) D) (E (J 199 D) D)) D) (E (J 209 D) D)) D) D) D) D) D) D) (E (J 261 D) D)) D) (E (J 285 D) D)) (E (J 299 D) D)) D) (E (J 335 D) D)) (E (J 359 D) D)) D) (E (J 421 D) D)) D) D) D) (E (J 685 D) D)) D) D) (E (J 1521 D) D)) D) D)) D) D) (E (J 85 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 177 D) D)) D) (E (J 181 D) D)) D) D) (E (J 189 D) D)) D) D) (E (J 199 D) D)) (E (J 203 D) D)) D) D) D) D) (E (J 225 D) D)) (E (J 231 D) D)) D) D) (E (J 249 D) D)) D) (E (J 265 D) D)) D) D) D) D) D) D) (E (J 357 D) D)) D) (E (J 403 D) D)) (E (J 433 D) D)) D) (E (J 513 D) D)) (E (J 569 D) D)) D) (E (J 739 D) D)) D) D) D) (E (J 2305 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1099 : (State.search 3655 4752 73 3).Closed :=
  checkCertificate_sound cert_chunk1099 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1100 : Certificate := (P (P (P (S (State.search 3655 4752 73 3) chunk1099) (E (J 87 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 183 D) D)) D) D) (E (J 189 D) D)) D) (E (J 195 D) D)) D) D) (E (J 205 D) D)) D) D) (E (J 215 D) D)) (E (J 219 D) D)) D) D) D) D) (E (J 245 D) D)) (E (J 253 D) D)) D) D) (E (J 275 D) D)) D) (E (J 295 D) D)) D) D) D) D) D) D) (E (J 413 D) D)) D) (E (J 477 D) D)) (E (J 519 D) D)) D) (E (J 639 D) D)) (E (J 727 D) D)) D) (E (J 1031 D) D)) D) D) D) (E (J 18851 D) D))) (E (J 89 D) D))) D) (E (J 95 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 193 D) D)) D) D) D) D) (E (J 205 D) D)) (E (J 207 D) D)) D) D) (E (J 215 D) D)) D) D) (E (J 225 D) D)) D) (E (J 233 D) D)) D) D) (E (J 247 D) D)) D) D) (E (J 263 D) D)) (E (J 269 D) D)) D) D) D) D) (E (J 309 D) D)) (E (J 319 D) D)) D) D) (E (J 357 D) D)) D) (E (J 391 D) D)) D) D) D) D) D) D) (E (J 629 D) D)) D) (E (J 789 D) D)) (E (J 913 D) D)) D) (E (J 1359 D) D)) (E (J 1833 D) D)) D) (E (J 7091 D) D))) (E (J 97 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1100 : (State.search 3655 4752 67 3).Closed :=
  checkCertificate_sound cert_chunk1100 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1101 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 243 D) D)) D) (E (J 247 D) D)) (E (J 249 D) D)) D) (E (J 253 D) D)) D) D) D) D) D) (E (J 271 D) D)) D) D) D) D) D) (E (J 295 D) D)) (E (J 299 D) D)) D) (E (J 309 D) D)) (E (J 313 D) D)) D) D) D) D) (E (J 345 D) D)) (E (J 353 D) D)) D) D) (E (J 379 D) D)) D) D) (E (J 411 D) D)) D) (E (J 437 D) D)) D) D) (E (J 485 D) D)) D) D) (E (J 553 D) D)) (E (J 583 D) D)) D) D) D) D) (E (J 807 D) D)) (E (J 883 D) D)) D) D) (E (J 1249 D) D)) D) (E (J 1777 D) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1101 : (State.search 215645 285120 123 2).Closed :=
  checkCertificate_sound cert_chunk1101 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1102 : Certificate := (P (P (P (P (S (State.search 3655 4752 67 3) chunk1100) D) D) (E (J 111 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 237 D) D)) D) D) D) D) D) (E (J 253 D) D)) (E (J 257 D) D)) D) (E (J 263 D) D)) (E (J 267 D) D)) D) D) D) D) (E (J 289 D) D)) (E (J 295 D) D)) D) D) (E (J 313 D) D)) D) D) (E (J 335 D) D)) D) (E (J 353 D) D)) D) D) (E (J 383 D) D)) D) D) (E (J 425 D) D)) (E (J 441 D) D)) D) D) D) D) (E (J 561 D) D)) (E (J 595 D) D)) D) D) (E (J 741 D) D)) D) (E (J 901 D) D)) D) D) D) D) D) D) (E (J 7069 D) D))) (E (J 113 D) D))) (E (J 117 (P (P (S (State.search 215645 285120 123 2) chunk1101) D) D)) (E (J 121 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1102 : (State.search 3655 4752 59 3).Closed :=
  checkCertificate_sound cert_chunk1102 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1103 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 321 D) D)) D) D) D) D) (E (J 333 D) D)) (E (J 337 D) D)) D) (E (J 343 D) D)) D) D) (E (J 351 D) D)) (E (J 355 D) D)) D) D) (E (J 367 D) D)) D) D) (E (J 379 D) D)) D) D) (E (J 393 D) D)) D) D) D) D) (E (J 419 D) D)) (E (J 425 D) D)) D) D) (E (J 447 D) D)) D) (E (J 461 D) D)) (E (J 471 D) D)) D) (E (J 489 D) D)) D) D) D) D) D) (E (J 557 D) D)) D) D) D) D) D) (E (J 663 D) D)) (E (J 685 D) D)) D) (E (J 739 D) D)) (E (J 769 D) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1103 : (State.search 193715 256608 187 2).Closed :=
  checkCertificate_sound cert_chunk1103 _ (by decide +kernel)

end OddValuation17
