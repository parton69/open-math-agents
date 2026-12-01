import OddValuation17.Certificate127

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1024 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 289 D) D)) (E (J 291 D) D)) D) (E (J 295 D) D)) D) D) (E (J 303 D) D)) (E (J 305 D) D)) D) D) (E (J 313 D) D)) D) D) (E (J 323 D) D)) D) D) (E (J 333 D) D)) D) D) D) D) (E (J 351 D) D)) (E (J 357 D) D)) D) D) (E (J 371 D) D)) D) (E (J 381 D) D)) (E (J 387 D) D)) D) (E (J 399 D) D)) D) D) D) D) D) (E (J 443 D) D)) D) D) D) D) D) (E (J 507 D) D)) (E (J 521 D) D)) D) (E (J 551 D) D)) (E (J 569 D) D)) D) D) D) D) (E (J 679 D) D)) (E (J 709 D) D)) D) D) (E (J 821 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1024 : (State.search 167485 221760 173 2).Closed :=
  checkCertificate_sound cert_chunk1024 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1025 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D (E (J 207 D) D)) D) D)) D) D) (E (P (P (P (P (P (P D D) (E (J 263 D) D)) D) (E (J 311 D) D)) D) D) D)) (E (P (P (P (P (P (P (P D D) (E (J 291 D) D)) D) (E (J 353 D) D)) D) D) (E (J 555 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 385 D) D)) D) (E (J 501 D) D)) D) D) (E (J 1033 D) D)) (E (J 1701 D) D)) D) D)) D) D) (E (J 75 (P (P (P (P (P (P (P (P D D) (E (J 511 D) D)) D) D) (E (J 867 D) D)) D) (E (J 1819 D) D)) D)) D)) (E (J 77 (P (P (P (P (P (P (P D D) (E (J 709 D) D)) D) D) (E (J 1651 D) D)) D) (E (J 310041 D) D))) D)) D) D) (E (J 91 (P (P D D) D)) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1025 : (State.search 159695 206760 51 3).Closed :=
  checkCertificate_sound cert_chunk1025 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1026 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E (J 111 D) D)) D)) D) (E (P (P (P (P D D) (E (J 115 D) D)) (E (J 119 D) D)) D) D)) (E (P (P (P (P (P (P D (E D D)) D) (E (J 119 D) D)) (E (J 121 D) D)) D) (E (J 127 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 119 D) D)) D) (E (J 125 D) D)) (E (J 127 D) D)) D) (E (J 133 D) D)) (E (J 137 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 135 D) D)) D) (E (J 141 D) D)) (E (J 143 D) D)) D) (E (J 151 D) D)) (E (J 157 D) D)) D) (E (J 167 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 131 D) D)) D) D) D) D) D) D) (E (J 151 D) D)) D) (E (J 159 D) D)) (E (J 163 D) D)) D) (E (J 173 D) D)) (E (J 179 D) D)) D) (E (J 193 D) D)) D) D) D) (E (J 235 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1026 : (State.search 3515 4560 83 3).Closed :=
  checkCertificate_sound cert_chunk1026 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1027 : Certificate := (P (P (P (P (P (S (State.search 3515 4560 83 3) chunk1026) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 139 D) D)) D) (E (J 143 D) D)) D) D) D) D) D) D) (E (J 165 D) D)) D) (E (J 175 D) D)) (E (J 181 D) D)) D) (E (J 193 D) D)) (E (J 201 D) D)) D) (E (J 219 D) D)) D) D) D) (E (J 273 D) D)) D) D) (E (J 351 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 151 D) D)) (E (J 153 D) D)) D) D) (E (J 161 D) D)) D) (E (J 167 D) D)) D) D) D) D) D) D) (E (J 201 D) D)) D) (E (J 215 D) D)) (E (J 223 D) D)) D) (E (J 241 D) D)) (E (J 253 D) D)) D) (E (J 283 D) D)) D) D) D) (E (J 381 D) D)) D) D) (E (J 549 D) D)) D) (E (J 823 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1027 : (State.search 3515 4560 73 3).Closed :=
  checkCertificate_sound cert_chunk1027 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1028 : Certificate := (P (P (P (S (State.search 3515 4560 73 3) chunk1027) (E (J 73 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 159 D) D)) (E (J 163 D) D)) D) D) (E (J 171 D) D)) D) (E (J 179 D) D)) D) D) D) D) D) D) (E (J 217 D) D)) D) (E (J 233 D) D)) (E (J 243 D) D)) D) (E (J 267 D) D)) (E (J 281 D) D)) D) (E (J 317 D) D)) D) D) D) (E (J 447 D) D)) D) D) (E (J 695 D) D)) D) (E (J 1199 D) D)) D) D)) (E (J 75 D) D))) D) (E (J 77 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 159 D) D)) D) D) (E (J 167 D) D)) (E (J 169 D) D)) D) D) D) D) (E (J 185 D) D)) (E (J 187 D) D)) D) D) (E (J 201 D) D)) D) (E (J 211 D) D)) D) D) D) D) D) D) (E (J 265 D) D)) D) (E (J 289 D) D)) (E (J 305 D) D)) D) (E (J 341 D) D)) (E (J 365 D) D)) D) (E (J 429 D) D)) D) D) D) (E (J 709 D) D)) D) D) (E (J 1645 D) D)) D) (E (J 195543 D) D))) (E (J 79 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1028 : (State.search 3515 4560 67 3).Closed :=
  checkCertificate_sound cert_chunk1028 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1029 : Certificate := (P (P (P (P (S (State.search 3515 4560 67 3) chunk1028) D) D) (E (J 89 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 185 D) D)) D) D) (E (J 193 D) D)) D) (E (J 199 D) D)) D) D) (E (J 209 D) D)) D) D) (E (J 219 D) D)) (E (J 225 D) D)) D) D) D) D) (E (J 251 D) D)) (E (J 259 D) D)) D) D) (E (J 283 D) D)) D) (E (J 303 D) D)) D) D) D) D) D) D) (E (J 429 D) D)) D) (E (J 499 D) D)) (E (J 545 D) D)) D) (E (J 677 D) D)) (E (J 777 D) D)) D) (E (J 1133 D) D)) D) D) D)) (E (J 91 D) D))) (E (J 93 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 197 D) D)) (E (J 199 D) D)) D) D) (E (J 207 D) D)) D) D) (E (J 215 D) D)) D) (E (J 223 D) D)) D) D) (E (J 235 D) D)) D) D) (E (J 251 D) D)) (E (J 255 D) D)) D) D) D) D) (E (J 291 D) D)) (E (J 301 D) D)) D) D) (E (J 335 D) D)) D) (E (J 363 D) D)) D) D) D) D) D) D) (E (J 561 D) D)) D) (E (J 685 D) D)) (E (J 775 D) D)) D) (E (J 1075 D) D)) (E (J 1351 D) D)) D) (E (J 2981 D) D)) D)) (E (J 95 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1029 : (State.search 3515 4560 59 3).Closed :=
  checkCertificate_sound cert_chunk1029 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1030 : Certificate := (E (J 113 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 231 D) D)) D) (E (J 235 D) D)) D) D) D) D) D) (E (J 251 D) D)) D) D) D) D) D) (E (J 271 D) D)) (E (J 273 D) D)) D) (E (J 283 D) D)) (E (J 287 D) D)) D) D) D) D) (E (J 313 D) D)) (E (J 319 D) D)) D) D) (E (J 339 D) D)) D) D) (E (J 365 D) D)) D) (E (J 385 D) D)) D) D) (E (J 423 D) D)) D) D) (E (J 475 D) D)) (E (J 495 D) D)) D) D) D) D) (E (J 649 D) D)) (E (J 697 D) D)) D) D) (E (J 907 D) D)) D) (E (J 1157 D) D)) D) D) D) D) D) D)) (E (J 119 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1030 : (State.power 3515 4560 53 1 2).Closed :=
  checkCertificate_sound cert_chunk1030 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1031 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 317 D) D)) (E (J 319 D) D)) D) (E (J 323 D) D)) D) D) D) D) D) D) (E (J 339 D) D)) D) D) D) D) (E (J 355 D) D)) (E (J 357 D) D)) D) (E (J 365 D) D)) D) D) (E (J 375 D) D)) (E (J 379 D) D)) D) D) (E (J 391 D) D)) D) D) (E (J 405 D) D)) D) D) (E (J 421 D) D)) D) D) D) D) (E (J 453 D) D)) (E (J 461 D) D)) D) D) (E (J 485 D) D)) D) (E (J 503 D) D)) (E (J 513 D) D)) D) (E (J 533 D) D)) D) D) D) D) D) (E (J 617 D) D)) D) D) D) D) D) (E (J 749 D) D)) (E (J 779 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1031 : (State.search 165205 218880 197 2).Closed :=
  checkCertificate_sound cert_chunk1031 _ (by decide +kernel)

end OddValuation17
