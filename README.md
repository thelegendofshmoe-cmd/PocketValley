# Pocket Valley

An animated village sim in 3D. You shape the land with mountains, water, forests and more, and tiny villagers live in it, get thirsty and hungry, and invent their own ways around what you do to them. Villages that last grow into towns and cities, and cities join into countries that trade with each other.

## Play

Open `index.html` in a browser. It's a few files, kept in the same folder, with nothing to install:

- `index.html`: the page itself
- `game.js`: the simulation, controls and saving
- `view3d.js`: the 3D view
- `powers.js`: the big powers (aliens, dragon, twister, volcano, falling star, spring)
- `doom.js`: the plague that spreads from place to place, and the nuke that ends a world
- `borders.js`: what neighboring countries think of each other (messengers, alliances, quarrels, joining)
- `gifts.js`: the gifts that lift one country, and the help or raids that follow
- `sea.js`: ships and settlers sailing to other coasts
- `ages.js`: the iron, steam and electric ages: who gets there, castles, factories, railways, power stations, cars and planes
- `moon.js`: the Moon: rockets, who flies there, the bases and the life in them
- `planet.js`: the second planet: starships, how each planet looks, and going from one to the other
- `war.js`: wars between countries: allies, armies, battles, places changing hands and the damage left behind
- `hard.js`: the troubles that slow people down, like trees that need time to grow back, and the ways out of them
- `ruins.js`: what happens to a town once everyone is gone, and the settlers who move back in
- `move.js`: moving a world to another device by copy and paste

Your world is saved in the browser as you play. Worlds saved by older versions still open, with everything where it was in the middle of the map and new land on every side. The old save is kept beside the new one.

## Controls

- **Land:** paint mountains, hills, water, forest, plains, sand or berry bushes. **Size** changes the brush for land, berries and floods, and shows it on the map for a moment. **Undo** takes back your last strokes.
- **Life:** drop in a band of people, deer or wolves.
- **Gifts:** rain, blessings, a wave of spring, a gold rush, a wise traveler, a festival and a hero. Pick one and tap a village.
- **Powers:** lightning, plague, floods, earthquakes, a falling star, a twister, a volcano, a dragon, an alien invasion and a nuke. Pick one and tap the map. The plague hangs over a place for weeks and travels with the people who carry it; a blessing or a wave of spring cures it. Black ground, broken houses and empty homes stay for days or weeks after the others. The nuke ends the whole world, after asking first, and then lets you pick the next one or undo it.
- **Look:** move around with one finger.
- **Move and zoom:** drag with two fingers to move and pinch to zoom, whichever tool is picked.
- **Spin and tilt:** tap the round compass button to turn a quarter, or drag it sideways to spin and up or down to tilt. Hold it to straighten the view. Twisting two fingers spins too.
- **Mouse and keyboard:** right-drag to spin and tilt, scroll to zoom, WASD or the arrow keys to move, Q and E to spin, R and F to tilt.
- **Flat map:** turn off **3D view** on the World sheet. The game also uses the flat map by itself where 3D isn't available.
- **Globe:** the globe button shows the whole world from space, and a second tap goes back down. Drag or flick to spin it, and pinch in on a spot to come down there.
- **The Moon:** tap it beside the globe, or tap **Go to the Moon** on the World sheet. Tap the Earth or **Back to Earth** to come home, and a base to see who lives there.
- **Overview map:** the map button above the compass shows the whole world. Tap a spot on it to go there.
- **Across the sea:** **Send a ship** and **Follow a ship** are on the World sheet.
- Tap a villager or trader to follow them and see their family and traits, or tap a village to see how it's doing.

## What happens in the valley

- Villagers invent ideas when they struggle: wells, bridges, roads, farming, warm clothes, granaries, fishing boats, palisades against wolves, temples and more.
- A tree that is cut down is gone. Its stump stays for about 12 days, then a young tree comes up and takes most of a year to grow tall. Woodcutters have to walk further and further until they learn to plant.
- The sea is salty. People who drink it get ill, so a place with no river, lake or well has to learn to boil sea water. Fresh water shows in a lighter blue.
- Fields that are planted over and over get tired and give less, until farmers learn to rest them. Some years the harvest fails in one part of the world. Deer and fish run out where too many are taken.
- Trash piles up around bigger places and makes people sick until they learn to clear it, and later to use it again. Factories and steam engines leave a brown haze that does the same, until cleaner power comes along.
- Countries with planes put up satellites. Dead ones stay in orbit as junk, and junk can hit a Moon rocket and send it back for repairs, until sweepers clear it.
- Gifts matter most in hard times: gold carries a place through a bad harvest, a blessing makes sea water safe for some days, and a wise traveler teaches the idea a place needs most.
- Villages grow into towns and then cities, with markets, halls and stone walls. Strong cities found countries with a capital, borders and a flag. Settlers who go far from their capital are free to found a country of their own.
- The world is a globe, 640 steps around and 256 from ice to ice, and holds about 1,200 people. A world saved before the globe keeps all its land and people on one side, and its second land across the sea, if it had one, becomes a continent on the other.
- Towns that build in stone go on through an iron, a steam and an electric age, each country at its own speed, with castles, windmills, factories, railways, steamships, street lights, tower blocks, hospitals, cars and planes.
- A country with planes can work out rockets and fly to the Moon. Two people go with each rocket and stay, their base grows with every flight, and children are born there.
- Once there are two countries, their towns send traders with a mule and cart, or a boat, to swap food, wood, stone and jugs of water. Places running short get help, and steady trade speeds up building and new ideas.
- Countries that touch send people to meet at the border. They may become allies and trade more, or fall out over a piece of land and face each other across it, which can shift the border. Nobody dies in these quarrels, and they make peace in the end. Close allies can join into one country. The Places list shows how neighbors get along and lets you bring them closer, stir up trouble or join them.
- A gift lifts one country for a while, and what it does with that depends on how it feels about its neighbors. Friends get carts, ideas and healers, and may pass the luck on. Rivals get raiders, who can carry off stores or take a village, and a few people may fall. The Places list shows which way each country leans.
- A place that knows boats can send a ship with up to 10 settlers to a far coast, where they found a new place, and later ships carry more people and ideas.
- A long quarrel can turn into a war. Allies join in, armies gather, march across the land and fight for the next place, and a side that wins can take it, even a city. People die, houses and walls stay broken until they are repaired, fields are trampled, and for some weeks there are fewer births, less food and less trade. You can start a war or make peace under Places, read about every war in History, or turn wars off in World.
- A town that empties stays behind as ruins. Its houses go gray, fall in and become low mossy walls while the forest grows over them. Neighbors carry off some of the stone. Now and then new settlers move in and take up the old name. Ruins are listed under Places, and a tap on one tells you its story.
- People pair up, have children who take after them, and carry family names. Each person has a trait or two, like brave, lazy or quick.
- Surprise events come along now and then: good harvests, sickness, wolf packs, wandering families, storms, cold snaps, a falling star or a lone saucer. You can turn them off on the World sheet.
- The big powers play out on the map. Aliens beam people up and bring most of them home with new ideas, a dragon burns houses until spears drive it off, a volcano leaves a mountain and good soil, and a fallen star leaves iron.
- The History sheet charts people and villages over time and keeps a timeline of births, deaths, inventions and your own powers.

## Android app

`android/` turns the game into an Android app that plays offline and updates itself. Its one permission is the internet, used only to fetch newer game files. The **Android app** workflow builds it, tries it on emulated Android 11 and 15 phones, signs it, and leaves it on the `android-builds` branch as `Pocket-Valley.apk`.

- **Changing the game:** edit the files in this folder as usual. The app packs every `.html` and `.js` here.
- **Sending a change to phones:** push it to `main`. Once the tests pass, the workflow puts the signed game on the `app-updates` branch, and the app picks it up the next time it's opened with a connection. The web link is updated by hand with the same files.
- **How the app updates:** it reads `latest.txt` from the address in `android/res/values/update.xml`, takes a newer game only if it is whole and signed with the app's own key, and goes back to the last one that worked if the new one doesn't open. It never writes to the world. With no connection it just plays.
- **A new app file** is only needed when something in `android/` changes. Raise `code` (and `name`) in `android/version.txt`, or the phone won't take it. If a game change needs the newer app, raise `SHELL` in `Updates.java` and `pack-update.mjs` too.
- **Signing:** the key is made from the repository secret `SIGNING_PHRASE` each time and never stored. Keep that phrase safe: an update made with any other phrase won't install over the app. `android/signing-cert.pem` is the public half, and a build stops if the phrase doesn't match it.
- **Moving a world:** on the World sheet, **Copy my world** on one device, then **Bring a world here** on the other.
