import OddValuation17.Certificate052

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk424 : Certificate := (P (P (P (P (P (P (P (S (State.search 120125 154908 61 3) chunk423) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 149 D) D)) D) (E (J 157 D) D)) D) D) D) (E (J 185 D) D)) D) D) (E (J 217 D) D)) D) (E (J 249 D) D)) D) D) (E (J 337 D) D)) (E (J 385 D) D)) D) (E (J 567 D) D)) D) D) (E (J 3165 D) D)) D)) D) D) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 199 D) D)) (E (J 207 D) D)) D) (E (J 225 D) D)) D) D) D) (E (J 283 D) D)) D) D) (E (J 367 D) D)) D) (E (J 473 D) D)) D) D) (E (J 921 D) D)) (E (J 1417 D) D)) D)) D)) D) D) (E (J 79 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 313 D) D)) (E (J 329 D) D)) D) (E (J 375 D) D)) (E (J 403 D) D)) D) (E (J 481 D) D)) D) D) D) (E (J 863 D) D)) D) D) (E (J 2825 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk424 : (State.search 120125 154908 47 3).Closed :=
  checkCertificate_sound cert_chunk424 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk425 : Certificate := (P (P (P (P (P (P (S (State.search 125 156 43 4) chunk409) (E (S (State.search 5125 6552 43 3) chunk411) (E (P (P (S (State.search 210125 268788 47 3) chunk412) D) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 137 D) D)) D) D) (E (J 153 D) D)) D) (E (J 169 D) D)) D) D) (E (J 205 D) D)) (E (J 223 D) D)) D) (E (J 273 D) D)) D) D) (E (J 451 D) D)) (E (J 601 D) D)) D) D)) D)) D))) D) (E (P (S (State.search 4625 5928 41 3) chunk415) D) (E (P (S (State.search 171125 219492 41 3) chunk417) D) D))) D) D) (E (P (P (P (P (S (State.search 3875 4992 41 3) chunk421) D) (E (J 127 (P (P (P (P (P (P (P (S (State.search 143375 189696 143 2) chunk422) D) (E (J 1803 D) D)) (E (J 2221 D) D)) D) D) (E (J 8455 D) D)) D)) (E (J 141 D) D))) D) D) (E (P (P (P (P (P (P (P (S (State.search 120125 154908 47 3) chunk424) D) (E (J 95 (P (P (P (P (P (P (P (P (P D (E (J 631 D) D)) D) (E (J 793 D) D)) (E (J 915 D) D)) D) (E (J 1365 D) D)) (E (J 1845 D) D)) D) (E (J 7271 D) D))) D)) (E (J 107 (P (P (P D (E (J 2103 D) D)) D) (E (J 6513 D) D))) D)) D) (E (J 147 D) D)) D) D) (E (P (P D D) D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk425 : (State.search 125 156 31 4).Closed :=
  checkCertificate_sound cert_chunk425 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk426 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 99 D) D)) D) D) D) (E (J 109 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 105 D) D)) D) D) D) (E (J 117 D) D)) D) D) (E (J 129 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 111 D) D)) (E (J 113 D) D)) D) (E (J 119 D) D)) D) D) D) (E (J 133 D) D)) D) D) (E (J 149 D) D)) D) (E (J 165 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 111 D) D)) D) (E (J 115 D) D)) (E (J 119 D) D)) D) (E (J 125 D) D)) D) D) D) (E (J 141 D) D)) D) D) (E (J 159 D) D)) D) (E (J 175 D) D)) D) D) (E (J 215 D) (E (J 223 D) D))) (E (P D (E (J 225 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk426 : (State.search 3625 4680 71 3).Closed :=
  checkCertificate_sound cert_chunk426 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk427 : Certificate := (P (P (P (P (P (S (State.search 3625 4680 71 3) chunk426) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 115 D) D)) D) (E (J 121 D) D)) (E (J 123 D) D)) D) (E (J 129 D) D)) (E (J 131 D) D)) D) (E (J 139 D) D)) D) D) D) (E (J 159 D) D)) D) D) (E (J 183 D) D)) D) (E (J 205 D) D)) D) D) (E (J 261 D) (E (J 275 D) D))) (E (J 291 D) (E (J 309 D) D))) D) (E (P (P (P (P D D) (E (J 277 D) D)) (E (J 311 D) D)) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 139 D) D)) D) (E (J 145 D) D)) (E (J 149 D) D)) D) (E (J 157 D) D)) (E (J 163 D) D)) D) (E (J 175 D) D)) D) D) D) (E (J 207 D) D)) D) D) (E (J 249 D) D)) D) (E (J 293 D) D)) D) D) (E (J 421 D) (E (J 457 D) D))) (E (J 501 D) (E (J 557 D) D))) D) (E (J 859 D) (E (J 1059 D) D))) D) D) (E (J 63 (P (P (P (P (P (P (P (P (P D D) (E (J 319 D) D)) D) D) (E (J 473 D) D)) (E (J 579 D) D)) D) (E (J 1113 D) D)) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk427 : (State.search 3625 4680 61 3).Closed :=
  checkCertificate_sound cert_chunk427 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk428 : Certificate := (P (P (P (P (S (State.search 3625 4680 61 3) chunk427) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 131 D) D)) D) D) D) D) D) D) (E (J 151 D) D)) D) (E (J 159 D) D)) (E (J 163 D) D)) D) (E (J 173 D) D)) (E (J 179 D) D)) D) (E (J 193 D) D)) D) D) D) (E (J 235 D) D)) D) D) (E (J 289 D) D)) D) (E (J 351 D) D)) D) D) (E (J 547 D) (E (J 609 D) D))) (E (J 691 D) (E (J 799 D) D))) D) (E (J 1623 D) (E (J 2521 D) D))) D)) (E (J 65 (P (P (P (P (P (P (P (P (P D (E (J 315 D) D)) D) (E (J 389 D) D)) D) D) (E (J 647 D) D)) (E (J 859 D) D)) D) (E (J 2997 D) D))) D))) D) D) (E (J 73 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 157 D) D)) (E (J 159 D) D)) D) D) (E (J 167 D) D)) D) (E (J 175 D) D)) D) D) D) D) D) D) (E (J 211 D) D)) D) (E (J 227 D) D)) (E (J 235 D) D)) D) (E (J 257 D) D)) (E (J 271 D) D)) D) (E (J 303 D) D)) D) D) D) (E (J 421 D) D)) D) D) (E (J 637 D) D)) D) (E (J 1033 D) D)) D) D)) (E (J 75 (P (P (P (P (P (P (P D (E (J 493 D) D)) D) D) (E (J 819 D) D)) D) (E (J 1617 D) D)) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk428 : (State.search 3625 4680 53 3).Closed :=
  checkCertificate_sound cert_chunk428 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk429 : Certificate := (P (P (P (P (P (S (State.search 3625 4680 53 3) chunk428) D) D) (E (J 87 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 183 D) D)) D) D) (E (J 191 D) D)) D) (E (J 197 D) D)) D) D) (E (J 207 D) D)) D) D) (E (J 217 D) D)) (E (J 221 D) D)) D) D) D) D) (E (J 249 D) D)) (E (J 255 D) D)) D) D) (E (J 279 D) D)) D) (E (J 299 D) D)) D) D) D) D) D) D) (E (J 421 D) D)) D) (E (J 487 D) D)) (E (J 531 D) D)) D) (E (J 657 D) D)) (E (J 749 D) D)) D) (E (J 1077 D) D)) D) D) D) (E (J 86589 D) D))) (E (J 91 (P (P (P D (E (J 2061 D) D)) D) D)) D))) D) (E (J 107 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 221 D) D)) D) D) D) D) D) (E (J 235 D) D)) (E (J 239 D) D)) D) (E (J 245 D) D)) (E (J 247 D) D)) D) D) D) D) (E (J 267 D) D)) (E (J 271 D) D)) D) D) (E (J 287 D) D)) D) D) (E (J 305 D) D)) D) (E (J 319 D) D)) D) D) (E (J 345 D) D)) D) D) (E (J 377 D) D)) (E (J 391 D) D)) D) D) D) D) (E (J 481 D) D)) (E (J 505 D) D)) D) D) (E (J 607 D) D)) D) (E (J 711 D) D)) D) D) D) D) D) D) (E (J 2283 D) D)) D) (E (J 8601 D) D))) (E (J 113 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk429 : (State.search 3625 4680 43 3).Closed :=
  checkCertificate_sound cert_chunk429 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk430 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 249 D) D)) (E (J 251 D) D)) D) D) (E (J 259 D) D)) D) (E (J 263 D) D)) (E (J 267 D) D)) D) (E (J 273 D) D)) D) D) D) D) D) (E (J 293 D) D)) D) D) D) D) D) (E (J 319 D) D)) (E (J 325 D) D)) D) (E (J 335 D) D)) (E (J 343 D) D)) D) D) D) D) (E (J 379 D) D)) (E (J 389 D) D)) D) D) (E (J 421 D) D)) D) D) (E (J 461 D) D)) D) (E (J 493 D) D)) D) D) (E (J 557 D) D)) D) D) (E (J 649 D) D)) (E (J 689 D) D)) D) D) D) D) (E (J 1029 D) D)) (E (J 1151 D) D)) D) D) (E (J 1865 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk430 : (State.search 148625 196560 131 2).Closed :=
  checkCertificate_sound cert_chunk430 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk431 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 365 D) D)) D) (E (J 369 D) D)) (E (J 371 D) D)) D) D) D) D) (E (J 383 D) D)) D) D) (E (J 391 D) D)) D) D) D) D) D) D) (E (J 413 D) D)) D) (E (J 419 D) D)) (E (J 423 D) D)) D) (E (J 431 D) D)) D) D) D) D) D) D) (E (J 461 D) D)) D) D) D) D) (E (J 489 D) D)) (E (J 495 D) D)) D) (E (J 509 D) D)) D) D) (E (J 529 D) D)) (E (J 537 D) D)) D) D) (E (J 563 D) D)) D) D) (E (J 593 D) D)) D) D) (E (J 627 D) D)) D) D) D) D) (E (J 699 D) D)) (E (J 717 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk431 : (State.search 134125 177840 239 2).Closed :=
  checkCertificate_sound cert_chunk431 _ (by decide +kernel)

end OddValuation17
