import OddValuation17.Certificate027

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk224 : Certificate := (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) D) (E (P (P (P (P (P D D) D) D) (E (J 127 D) D)) D) D)) (E (P (P (P (P (P (P D D) D) D) (E (J 131 D) D)) D) (E (J 135 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 137 D) D)) D) (E (J 143 D) D)) (E (J 147 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 141 D) D)) D) (E (J 147 D) D)) (E (J 151 D) D)) D) (E (J 159 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 129 D) D)) D) D) D) D) D) D) (E (J 149 D) D)) D) (E (J 157 D) D)) (E (J 161 D) D)) D) (E (J 171 D) D)) (E (J 177 D) D)) D) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk224 : (State.search 845 1098 95 3).Closed :=
  checkCertificate_sound cert_chunk224 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk225 : Certificate := (P (P (P (P (P (P (S (State.search 845 1098 95 3) chunk224) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 143 D) D)) D) (E (J 147 D) D)) D) D) D) D) D) D) (E (J 173 D) D)) D) (E (J 183 D) D)) (E (J 189 D) D)) D) (E (J 203 D) D)) (E (J 211 D) D)) D) (E (J 229 D) (E (J 235 D) D))) D) D) D) (E (P (P (P (P (P (P (P D (E (J 207 D) D)) (E (J 215 D) D)) D) (E (J 237 D) D)) D) D) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 151 D) D)) (E (J 153 D) D)) D) D) (E (J 161 D) D)) D) (E (J 167 D) D)) D) D) D) D) D) D) (E (J 201 D) D)) D) (E (J 213 D) D)) (E (J 221 D) D)) D) (E (J 241 D) D)) (E (J 253 D) (E (J 259 D) D))) D) (E (J 281 D) (E (J 291 D) D))) D) D) D) (E (J 381 D) (E (J 399 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 229 D) D)) D) (E (J 251 D) D)) (E (J 263 D) D)) D) (E (J 293 D) D)) D) D) D) (E (J 403 D) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk225 : (State.search 845 1098 83 3).Closed :=
  checkCertificate_sound cert_chunk225 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk226 : Certificate := (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 153 D) D)) D) D) D) D) (E (J 165 D) D)) (E (J 169 D) D)) D) D) (E (J 179 D) D)) D) (E (J 187 D) D)) D) D) D) D) D) D) (E (J 227 D) D)) D) (E (J 245 D) D)) (E (J 257 D) D)) D) (E (J 283 D) D)) (E (J 299 D) (E (J 307 D) D))) D) (E (J 339 D) (E (J 353 D) D))) D) D) D) (E (J 495 D) (E (J 527 D) D))) D) D) (E (J 821 D) (E (J 929 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 255 D) D)) (E (J 267 D) D)) D) (E (J 295 D) D)) (E (J 313 D) D)) D) (E (J 359 D) D)) D) D) D) (E (J 537 D) D)) D) D) (E (J 943 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk226 : (State.power 845 1098 79 1 2).Closed :=
  checkCertificate_sound cert_chunk226 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk227 : Certificate := (E (J 81 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 165 D) D)) D) D) (E (J 171 D) D)) D) D) (E (J 179 D) D)) (E (J 183 D) D)) D) D) D) D) (E (J 199 D) D)) (E (J 203 D) D)) D) D) (E (J 219 D) D)) D) (E (J 231 D) D)) D) D) D) D) D) D) (E (J 297 D) D)) D) (E (J 329 D) D)) (E (J 349 D) D)) D) (E (J 399 D) (E (J 415 D) D))) (E (J 431 D) (E (J 451 D) D))) D) (E (J 523 D) (E (J 553 D) D))) D) D) D) (E (J 1005 D) (E (J 1149 D) D))) D) D) (E (J 5229 D) (E (J 20911 D) D)))) (E (J 81 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 315 D) D)) D) (E (J 351 D) D)) (E (J 373 D) D)) D) (E (J 431 D) D)) (E (J 469 D) D)) D) (E (J 579 D) D)) D) D) D) (E (J 1235 D) D)) D) D) (E (J 162789 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk227 : (State.power 845 1098 73 1 2).Closed :=
  checkCertificate_sound cert_chunk227 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk228 : Certificate := (E (J 83 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 171 D) D)) D) (E (J 175 D) D)) D) D) (E (J 183 D) D)) D) D) (E (J 193 D) D)) (E (J 195 D) D)) D) D) D) D) (E (J 217 D) D)) (E (J 221 D) D)) D) D) (E (J 239 D) D)) D) (E (J 253 D) D)) D) D) D) D) D) D) (E (J 335 D) D)) D) (E (J 377 D) D)) (E (J 403 D) D)) D) (E (J 471 D) (E (J 491 D) D))) (E (J 517 D) (E (J 543 D) D))) D) (E (J 653 D) (E (J 701 D) D))) D) D) D) (E (J 1629 D) (E (J 2045 D) D))) D) D)) (E (J 85 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 359 D) D)) D) (E (J 407 D) D)) (E (J 437 D) D)) D) (E (J 517 D) D)) (E (J 575 D) D)) D) (E (J 749 D) D)) D) D) D) (E (J 2393 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk228 : (State.power 845 1098 71 1 2).Closed :=
  checkCertificate_sound cert_chunk228 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk229 : Certificate := (E (J 89 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 183 D) D)) (E (J 185 D) D)) D) D) (E (J 193 D) D)) D) D) (E (J 199 D) D)) D) (E (J 207 D) D)) D) D) (E (J 217 D) D)) D) D) (E (J 229 D) D)) (E (J 233 D) D)) D) D) D) D) (E (J 263 D) D)) (E (J 271 D) D)) D) D) (E (J 297 D) D)) D) (E (J 321 D) D)) D) D) D) D) D) D) (E (J 465 D) D)) D) (E (J 547 D) D)) (E (J 603 D) (E (J 637 D) D))) D) (E (J 771 D) (E (J 831 D) D))) (E (J 903 D) (E (J 991 D) D))) D) (E (J 1425 D) (E (J 1677 D) D))) D) D) D)) (E (J 91 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 519 D) D)) D) (E (J 623 D) D)) (E (J 695 D) D)) D) (E (J 929 D) D)) (E (J 1127 D) D)) D) (E (J 2075 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk229 : (State.power 845 1098 67 1 2).Closed :=
  checkCertificate_sound cert_chunk229 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk230 : Certificate := (E (J 103 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 221 D) D)) (E (J 225 D) D)) D) (E (J 229 D) D)) (E (J 233 D) D)) D) D) D) D) (E (J 249 D) D)) (E (J 253 D) D)) D) D) (E (J 267 D) D)) D) D) (E (J 281 D) D)) D) (E (J 293 D) D)) D) D) (E (J 315 D) D)) D) D) (E (J 343 D) D)) (E (J 353 D) D)) D) D) D) D) (E (J 427 D) D)) (E (J 445 D) D)) D) D) (E (J 523 D) D)) D) (E (J 599 D) D)) D) D) D) D) D) D) (E (J 1425 D) D)) D) (E (J 2631 D) (E (J 3371 D) D))) (E (J 4757 D) (E (J 8087 D) D))) D)) (E (J 107 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 607 D) D)) D) (E (J 711 D) D)) D) D) D) D) D) D) (E (J 2285 D) D)) D) (E (J 8643 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk230 : (State.power 845 1098 61 1 2).Closed :=
  checkCertificate_sound cert_chunk230 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk231 : Certificate := (E (J 111 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 235 D) D)) D) D) D) D) D) (E (J 253 D) D)) (E (J 255 D) D)) D) (E (J 263 D) D)) (E (J 267 D) D)) D) D) D) D) (E (J 289 D) D)) (E (J 295 D) D)) D) D) (E (J 311 D) D)) D) D) (E (J 333 D) D)) D) (E (J 351 D) D)) D) D) (E (J 381 D) D)) D) D) (E (J 423 D) D)) (E (J 439 D) D)) D) D) D) D) (E (J 555 D) D)) (E (J 591 D) D)) D) D) (E (J 735 D) D)) D) (E (J 891 D) D)) D) D) D) D) D) D) (E (J 6437 D) D))) (E (J 113 (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 927 D) D)) D) (E (J 1189 D) D)) D) D) D) D) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk231 : (State.power 845 1098 59 1 2).Closed :=
  checkCertificate_sound cert_chunk231 _ (by decide +kernel)

end OddValuation17
