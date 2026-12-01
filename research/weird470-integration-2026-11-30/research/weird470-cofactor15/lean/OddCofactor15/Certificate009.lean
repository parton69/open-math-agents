import OddCofactor15.Certificate008
namespace OddCofactor15
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk72 : Certificate := (P (P (P (P (S (State.search 65 84 67 3) chunk71) D) D) (E (J 65 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 135 D) D)) D) (E (J 139 D) D)) D) D) D) D) D) D) (E (J 161 D) D)) D) (E (J 171 D) D)) (E (J 175 D) D)) D) (E (J 187 D) D)) (E (J 195 D) D)) D) (E (J 211 D) D)) D) D) D) (E (J 261 D) D)) D) D) (E (J 331 D) D)) D) (E (J 413 D) (E (J 443 D) D))) D) D) (E (J 721 D) (E (J 831 D) D))) (E (J 993 D) (E (J 1233 D) D))) D) (E (J 5649 D) D))) (E (J 67 (P (P (P (P (P (P (P (P (P D D) (E (J 363 D) D)) D) (E (J 465 D) D)) D) D) (E (J 891 D) D)) (E (J 1349 D) D)) D)) D))) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 139 D) D)) D) D) (E (J 145 D) D)) D) (E (J 151 D) D)) D) D) D) D) D) D) (E (J 177 D) D)) D) (E (J 187 D) D)) (E (J 193 D) D)) D) (E (J 209 D) D)) (E (J 217 D) D)) D) (E (J 239 D) D)) D) D) D) (E (J 305 D) D)) D) D) (E (J 405 D) D)) D) (E (J 535 D) (E (J 585 D) D))) D) D) (E (J 1191 D) (E (J 1527 D) D))) (E (J 2177 D) (E (J 3793 D) D))) D)) (E (J 69 (P (P (P (P (P (P (P (P (P D D) D) (E (J 457 D) D)) D) (E (J 631 D) D)) D) D) (E (J 1793 D) D)) (E (J 5655 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk72 : (State.search 65 84 59 3).Closed :=
  checkCertificate_sound cert_chunk72 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk73 : Certificate := (P (P (P (P (P (P (S (State.search 65 84 59 3) chunk72) D) D) (E (J 79 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 161 D) D)) D) D) (E (J 167 D) D)) (E (J 169 D) D)) D) D) D) D) (E (J 185 D) D)) (E (J 189 D) D)) D) D) (E (J 201 D) D)) D) (E (J 211 D) D)) D) D) D) D) D) D) (E (J 267 D) D)) D) (E (J 291 D) D)) (E (J 307 D) D)) D) (E (J 345 D) D)) (E (J 369 D) D)) D) (E (J 433 D) D)) D) D) D) (E (J 721 D) D)) D) D) (E (J 1711 D) D)) D)) (E (J 81 (P (P (P (P (P (P D D) D) (E (J 963 D) D)) D) D) (E (J 4255 D) D))) D))) D) D) (E (J 97 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 199 D) D)) (E (J 201 D) D)) D) D) D) D) (E (J 213 D) D)) (E (J 215 D) D)) D) D) (E (J 225 D) D)) D) D) (E (J 235 D) D)) D) (E (J 245 D) D)) D) D) (E (J 259 D) D)) D) D) (E (J 277 D) D)) (E (J 285 D) D)) D) D) D) D) (E (J 329 D) D)) (E (J 341 D) D)) D) D) (E (J 385 D) D)) D) (E (J 423 D) D)) D) D) D) D) D) D) (E (J 719 D) D)) D) (E (J 937 D) D)) (E (J 1115 D) D)) D) (E (J 1861 D) D)) (E (J 2883 D) D)) D)) (E (J 101 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk73 : (State.search 65 84 47 3).Closed :=
  checkCertificate_sound cert_chunk73 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk74 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 243 D) D)) (E (J 245 D) D)) D) D) (E (J 251 D) D)) D) (E (J 255 D) D)) (E (J 259 D) D)) D) (E (J 263 D) D)) D) D) D) D) D) (E (J 283 D) D)) D) D) D) D) D) (E (J 307 D) D)) (E (J 313 D) D)) D) (E (J 323 D) D)) (E (J 329 D) D)) D) D) D) D) (E (J 363 D) D)) (E (J 371 D) D)) D) D) (E (J 399 D) D)) D) D) (E (J 435 D) D)) D) (E (J 465 D) D)) D) D) (E (J 523 D) D)) D) D) (E (J 601 D) D)) (E (J 635 D) D)) D) D) D) D) (E (J 913 D) D)) (E (J 1009 D) D)) D) D) (E (J 1519 D) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk74 : (State.search 2795 3696 129 2).Closed :=
  checkCertificate_sound cert_chunk74 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk75 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 281 D) D)) D) D) (E (J 287 D) D)) (E (J 289 D) D)) D) D) (E (J 297 D) D)) D) D) (E (J 305 D) D)) D) D) (E (J 315 D) D)) D) D) D) D) (E (J 331 D) D)) (E (J 335 D) D)) D) D) (E (J 347 D) D)) D) (E (J 357 D) D)) (E (J 361 D) D)) D) (E (J 373 D) D)) D) D) D) D) D) (E (J 411 D) D)) D) D) D) D) D) (E (J 467 D) D)) (E (J 477 D) D)) D) (E (J 503 D) D)) (E (J 517 D) D)) D) D) D) D) (E (J 607 D) D)) (E (J 631 D) D)) D) D) (E (J 719 D) D)) D) D) (E (J 843 D) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk75 : (State.search 2665 3528 165 2).Closed :=
  checkCertificate_sound cert_chunk75 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk76 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 477 D) D)) D) (E (J 483 D) D)) D) D) D) (E (J 495 D) D)) D) D) (E (J 505 D) D)) D) (E (J 513 D) D)) D) D) (E (J 523 D) D)) D) D) (E (J 537 D) D)) D) D) D) (E (J 555 D) D)) D) D) (E (J 569 D) D)) D) (E (J 579 D) D)) (E (J 585 D) D)) D) D) D) D) (E (J 617 D) D)) D) D) (E (J 637 D) D)) D) D) D) D) D) D) (E (J 697 D) D)) D) (E (J 717 D) D)) (E (J 727 D) D)) D) (E (J 751 D) D)) D) D) D) D) D) D) (E (J 849 D) D)) D) D) D) D) (E (J 945 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk76 : (State.search 2405 3192 283 2).Closed :=
  checkCertificate_sound cert_chunk76 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk77 : Certificate := (P (P (P (P (P (P (S (State.search 65 84 47 3) chunk73) D) (E (J 119 (P (P (P (P (S (State.search 2795 3696 129 2) chunk74) (E (J 2381 D) D)) D) D) D)) (E (J 127 D) D))) (E (J 139 (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 2665 3528 165 2) chunk75) (E (J 963 D) D)) D) D) (E (J 1241 D) D)) D) D) (E (J 1803 D) D)) (E (J 2145 D) D)) D) D) D) D)) (E (J 151 D) D))) D) (E (J 217 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 2405 3192 283 2) chunk76) (E (J 969 D) D)) D) (E (J 1019 D) D)) D) D) (E (J 1109 D) D)) (E (J 1143 D) D)) D) D) (E (J 1267 D) D)) D) D) (E (J 1427 D) D)) D) D) (E (J 1643 D) D)) D) D) D) D) (E (J 2253 D) D)) (E (J 2445 D) D)) D) D) (E (J 3315 D) D)) D) (E (J 4403 D) D)) (E (J 5297 D) D)) D) (E (J 9083 D) D)) D) D)) (E (J 257 D) D))) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk77 : (State.search 65 84 35 3).Closed :=
  checkCertificate_sound cert_chunk77 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk78 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) D) (E (P (P (P (P (P D D) D) D) (E (J 127 D) D)) D) D)) (E (P (P (P (P (P (P D D) D) D) (E (J 131 D) D)) D) (E (J 135 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 137 D) D)) D) (E (J 143 D) D)) (E (J 147 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 141 D) D)) D) (E (J 147 D) D)) (E (J 151 D) D)) D) (E (J 159 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 149 D) D)) D) (E (J 157 D) D)) (E (J 161 D) D)) D) (E (J 171 D) D)) (E (J 177 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 147 D) D)) D) D) D) D) D) D) (E (J 173 D) D)) D) (E (J 183 D) D)) (E (J 189 D) D)) D) (E (J 203 D) D)) (E (J 211 D) D)) D) (E (J 229 D) D)) D) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk78 : (State.search 845 1098 89 3).Closed :=
  checkCertificate_sound cert_chunk78 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk79 : Certificate := (P (P (P (P (P (P (P (P (S (State.search 845 1098 89 3) chunk78) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 161 D) D)) D) (E (J 167 D) D)) D) D) D) D) D) D) (E (J 201 D) D)) D) (E (J 213 D) D)) (E (J 221 D) D)) D) (E (J 241 D) D)) (E (J 253 D) D)) D) (E (J 281 D) D)) D) D) D) (E (J 381 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 179 D) D)) D) (E (J 187 D) D)) D) D) D) D) D) D) (E (J 227 D) D)) D) (E (J 245 D) D)) (E (J 257 D) D)) D) (E (J 283 D) D)) (E (J 299 D) D)) D) (E (J 339 D) D)) D) D) D) (E (J 495 D) D)) D) D) (E (J 821 D) D)) D) D)) D) D) (E (J 81 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 219 D) D)) D) (E (J 231 D) D)) D) D) D) D) D) D) (E (J 297 D) D)) D) (E (J 329 D) D)) (E (J 349 D) D)) D) (E (J 399 D) D)) (E (J 431 D) D)) D) (E (J 523 D) D)) D) D) D) (E (J 1005 D) D)) D) D) (E (J 5227 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk79 : (State.search 845 1098 73 3).Closed :=
  checkCertificate_sound cert_chunk79 _ (by decide +kernel)

end OddCofactor15
